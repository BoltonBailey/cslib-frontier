"""Download the files of a GitHub Actions artifact with parallel range requests (#10473).

`gh run download` fetches an artifact's zip over one connection, about 100 MB/s, and then unzips
it. The storage behind the artifact API serves byte ranges concurrently, and an artifact uploaded
with `compression-level: 0` stores its files uncompressed, so each file is a contiguous range of
the zip. `fetch` reads the zip's directory from its last bytes and writes every file's range
straight to its destination, the large ones through several connections at once.

Nothing here is trusted by the caller: `fetch` returns files whose names and sizes it checked
against the limits it was given, and the caller validates their contents as it would after any
other download. Every failure raises `Unavailable`, after which the caller may fall back to
`gh run download`; `fetch` leaves the destination's files for the caller to delete.
"""
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor, as_completed
import http.client
import io
import os
from pathlib import Path
import re
import struct
import threading
import time
import urllib.error
import urllib.request
import zipfile
import zlib

API = "https://api.github.com"
# The zip's directory is read from this many trailing bytes; a handoff's is under 300 bytes.
TAIL_BYTES = 64 * 1024
LOCAL_HEADER = struct.Struct("<4s5H3L2H")
CHUNK = 1024 * 1024
# A part below this size is not worth its own connection.
MIN_PART_BYTES = 8 * 1024 * 1024
WORKERS = 16
# Requests per part, counting the first; a retry resumes where the part stopped.
ATTEMPTS = 3
SOCKET_SECONDS = 30
CONTENT_RANGE = re.compile(r"bytes ([0-9]+)-([0-9]+)/([0-9]+)")
TRANSPORT = (OSError, http.client.HTTPException)


class Unavailable(RuntimeError):
    """The artifact could not be downloaded this way."""


class _WriteFailed(Exception):
    """Writing to the destination failed; asking the server again would not help."""


def need(condition: bool, message: str) -> None:
    if not condition:
        raise Unavailable(message)


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *arguments, **keywords):
        return None


def signed_url(repository: str, artifact_id: int, token: str, *, api: str = API) -> str:
    """The storage URL the artifact API redirects to. The token goes to the API only."""
    request = urllib.request.Request(
        f"{api}/repos/{repository}/actions/artifacts/{artifact_id}/zip",
        headers={"Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28"})
    try:
        with urllib.request.build_opener(_NoRedirect).open(request, timeout=SOCKET_SECONDS):
            pass
    except urllib.error.HTTPError as response:
        response.close()
        location = response.headers.get("Location", "")
        if response.code == 302 and location.startswith("https://"):
            return location
        raise Unavailable(f"the artifact API answered {response.code}") from None
    except (*TRANSPORT, ValueError) as error:
        raise Unavailable(f"the artifact API request failed: {error}") from None
    raise Unavailable("the artifact API did not redirect to a download")


class Blob:
    """Byte ranges of one immutable object behind `url`."""

    def __init__(self, url: str, deadline: float):
        self.url, self.deadline, self.etag = url, deadline, None
        self.stop = threading.Event()
        try:
            with self.open(0, 0) as response:
                self.size = self.check(response, 0, 0)
                self.etag = response.headers.get("ETag")
        except TRANSPORT as error:
            raise Unavailable(f"a range request failed: {error}") from None

    def open(self, first: int, last: int):
        """Request a range. A status other than success is final; `TRANSPORT` errors, which
        the caller may retry, pass through."""
        need(not self.stop.is_set(), "the download was stopped")
        remaining = self.deadline - time.monotonic()
        need(remaining > 0, "the download ran out of time")
        headers = {"Range": f"bytes={first}-{last}"}
        if self.etag:
            headers["If-Match"] = self.etag
        try:
            return urllib.request.urlopen(urllib.request.Request(self.url, headers=headers),
                                          timeout=min(SOCKET_SECONDS, remaining))
        except urllib.error.HTTPError as response:
            response.close()
            raise Unavailable(f"a range request was answered {response.code}") from None

    @staticmethod
    def check(response, first: int, last: int) -> int:
        """The object's size, from a response that must hold exactly `first`..`last`."""
        match = CONTENT_RANGE.fullmatch(response.headers.get("Content-Range", ""))
        need(response.status == 206 and match is not None, "the server ignored the range")
        low, high, size = map(int, match.groups())
        need((low, high) == (first, last) and last < size, "the server sent another range")
        return size

    def read(self, first: int, length: int) -> bytes:
        """A short range, in memory."""
        need(0 < length <= TAIL_BYTES and 0 <= first and first + length <= self.size,
             "a range lies outside the artifact")
        try:
            with self.open(first, first + length - 1) as response:
                self.check(response, first, first + length - 1)
                data = response.read(length + 1)
        except TRANSPORT as error:
            raise Unavailable(f"a range request failed: {error}") from None
        need(len(data) == length, "a range was cut short")
        return data

    def copy(self, first: int, length: int, descriptor: int, offset: int) -> None:
        """Write `length` bytes from `first` to `descriptor` at `offset`.

        A connection that cannot be opened or that breaks is replaced, resuming where the part
        stopped, for at most ATTEMPTS requests. A failed write is not retried.
        """
        done, buffer = 0, bytearray(CHUNK)
        view = memoryview(buffer)
        for attempt in range(ATTEMPTS):
            try:
                with self.open(first + done, first + length - 1) as response:
                    self.check(response, first + done, first + length - 1)
                    while done < length:
                        need(not self.stop.is_set(), "the download was stopped")
                        need(time.monotonic() < self.deadline, "the download ran out of time")
                        count = response.readinto(view[:min(CHUNK, length - done)])
                        if not count:
                            break
                        try:
                            written = 0
                            while written < count:
                                written += os.pwrite(descriptor, view[written:count],
                                                     offset + done + written)
                        except OSError as error:
                            raise _WriteFailed(str(error)) from None
                        done += count
            except TRANSPORT as error:
                need(attempt + 1 < ATTEMPTS, f"a range request failed: {error}")
                continue
            if done == length:
                return
        raise Unavailable("a range was cut short")


class _Tail(io.RawIOBase):
    """The object as a seekable file of which only the trailing bytes can be read."""

    def __init__(self, blob: Blob):
        self.size, self.position = blob.size, 0
        self.start = max(0, blob.size - TAIL_BYTES)
        self.data = blob.read(self.start, blob.size - self.start)

    def readable(self) -> bool:
        return True

    def seekable(self) -> bool:
        return True

    def tell(self) -> int:
        return self.position

    def seek(self, offset: int, whence: int = os.SEEK_SET) -> int:
        base = {os.SEEK_SET: 0, os.SEEK_CUR: self.position, os.SEEK_END: self.size}[whence]
        self.position = max(0, base + offset)
        return self.position

    def read(self, count: int = -1) -> bytes:
        end = self.size if count is None or count < 0 else min(self.size, self.position + count)
        if end <= self.position:
            return b""
        need(self.position >= self.start, "the zip directory is not at the end of the artifact")
        data = self.data[self.position - self.start:end - self.start]
        self.position = end
        return data


def members(blob: Blob,
            limits: dict[str, int] | Sequence[dict[str, int]]) -> dict[str, tuple[int, int, int]]:
    """Where each file's bytes are: name -> (first byte, size, CRC-32).

    The zip must hold exactly the files named in `limits` (or in one of its candidate mappings
    when a sequence is given), each stored uncompressed, unencrypted and no larger than its limit.
    """
    try:
        with zipfile.ZipFile(_Tail(blob)) as archive:
            entries = archive.infolist()
    except (zipfile.BadZipFile, OSError, ValueError, KeyError, struct.error) as error:
        raise Unavailable(f"the zip directory is unreadable: {error}") from None
    candidates = [limits] if isinstance(limits, dict) else list(limits)
    entry_names = sorted(entry.filename for entry in entries)
    matched = next((candidate for candidate in candidates if sorted(candidate) == entry_names), None)
    need(matched is not None, "the artifact does not hold exactly the expected files")
    assert matched is not None
    found = {}
    for entry in entries:
        need(entry.compress_type == zipfile.ZIP_STORED and not entry.flag_bits & 0x1
             and entry.compress_size == entry.file_size
             and 0 < entry.file_size <= matched[entry.filename],
             f"{entry.filename} is not stored whole or exceeds its limit")
        need(0 <= entry.header_offset <= blob.size - LOCAL_HEADER.size,
             f"{entry.filename} lies outside the artifact")
        header = LOCAL_HEADER.unpack(blob.read(entry.header_offset, LOCAL_HEADER.size))
        need(header[0] == b"PK\x03\x04", f"{entry.filename} has no local header")
        first = entry.header_offset + LOCAL_HEADER.size + header[9] + header[10]
        need(first + entry.file_size <= blob.size, f"{entry.filename} lies outside the artifact")
        found[entry.filename] = (first, entry.file_size, entry.CRC)
    spans = sorted((first, first + size) for first, size, _ in found.values())
    need(all(end <= start for (_, end), (start, _) in zip(spans, spans[1:])),
         "the artifact's files overlap")
    return found


def parts(size: int, workers: int) -> list[tuple[int, int]]:
    """Split `size` bytes into at most `workers` contiguous (offset, length) parts."""
    count = max(1, min(workers, size // MIN_PART_BYTES))
    step = -(-size // count)
    return [(offset, min(step, size - offset)) for offset in range(0, size, step)]


def fetch(repository: str, artifact_id: int, destination: Path,
          limits: dict[str, int] | Sequence[dict[str, int]], *,
          token: str, seconds: float, workers: int = WORKERS, check_crc: int = 1024 * 1024,
          api: str = API) -> int:
    """Write the artifact's files, named as in `limits`, into `destination`; return their size.

    Files up to `check_crc` bytes are compared with the CRC-32 in the zip directory. Larger ones
    are not read a second time: the caller checks them against a digest of its own.
    """
    deadline = time.monotonic() + seconds
    blob = Blob(signed_url(repository, artifact_id, token, api=api), deadline)
    found = members(blob, limits)
    for name, (first, size, crc) in found.items():
        need(name not in (".", "..") and Path(name).name == name, f"unsafe file name: {name!r}")
        descriptor = None
        try:
            descriptor = os.open(
                destination / name,
                os.O_RDWR | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0), 0o644)
            os.ftruncate(descriptor, size)
            pieces = parts(size, workers)
            with ThreadPoolExecutor(len(pieces)) as pool:
                try:
                    # In order of completion, so that the first failure stops the other parts.
                    for result in as_completed([
                            pool.submit(blob.copy, first + offset, length, descriptor, offset)
                            for offset, length in pieces]):
                        result.result()
                finally:
                    # Also on an interrupt: the pool waits for its threads, which stop here.
                    blob.stop.set()
            blob.stop.clear()
            if size <= check_crc:
                need(zlib.crc32(os.pread(descriptor, size, 0)) == crc,
                     f"{name} does not match its checksum")
        except (OSError, _WriteFailed) as error:
            raise Unavailable(f"writing {name} failed: {error}") from None
        finally:
            if descriptor is not None:
                os.close(descriptor)
    return sum(size for _, size, _ in found.values())
