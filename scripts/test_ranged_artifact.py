#!/usr/bin/env python3
"""Tests for scripts/cache/ranged_artifact.py against a local server."""
import errno
import http.server
import io
import os
from pathlib import Path
import re
import sys
import tempfile
import threading
import time
import unittest
import urllib.error
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent / "cache"))
import ranged_artifact as ranged  # noqa: E402

ARCHIVE = bytes(range(256)) * 4000 + b"tail"
METADATA = b'{"archive": {}}\n'
LIMITS = {"build.tar.gz": 2 * len(ARCHIVE), "metadata.json": 1024}


def bundle(files=None, compression=zipfile.ZIP_STORED) -> bytes:
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w", compression) as archive:
        for name, data in (files or {"build.tar.gz": ARCHIVE, "metadata.json": METADATA}).items():
            archive.writestr(name, data)
    return stream.getvalue()


class Server(http.server.ThreadingHTTPServer):
    """Serves `blob` by range. `mode` selects a fault; `requests` records what was asked."""
    daemon_threads = True

    def __init__(self, blob: bytes, mode: str = ""):
        super().__init__(("127.0.0.1", 0), Handler)
        self.blob, self.mode, self.requests, self.lock = blob, mode, [], threading.Lock()
        self.cut = set()
        threading.Thread(target=self.serve_forever, args=(0.01,), daemon=True).start()

    def handle_error(self, request, client_address):
        if not isinstance(sys.exception(), (BrokenPipeError, ConnectionResetError)):
            super().handle_error(request, client_address)

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self.server_address[1]}"


class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *arguments):
        pass

    def do_GET(self):
        server = self.server
        if self.path.startswith("/repos/"):
            server.requests.append((self.path, self.headers.get("Authorization")))
            self.send_response(int(server.mode or 302))
            self.send_header("Location", "https://storage.invalid/blob?sig=1")
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        first, last = map(int, re.fullmatch(r"bytes=(\d+)-(\d+)", self.headers["Range"]).groups())
        with server.lock:
            server.requests.append((first, last, self.headers.get("If-Match")))
            large = last - first >= ranged.TAIL_BYTES  # a part, not the zip directory
            cut = large and (server.mode == "cut-always"
                             or server.mode == "cut-once" and last not in server.cut)
            server.cut.add(last)  # a resumed part keeps its last byte
        if server.mode == "no-ranges":
            self.send_response(200)
            self.send_header("Content-Length", str(len(server.blob)))
            self.end_headers()
            self.wfile.write(server.blob)
            return
        if server.mode == "slow" and large:
            time.sleep(0.3)
        if server.mode == "refuse-last" and large and last >= len(server.blob) // 2:
            self.send_error(403)
            return
        if server.mode == "shifted":
            first, last = first + 1, last + 1
        data = server.blob[first:last + 1]
        self.send_response(206)
        self.send_header("Content-Range", f"bytes {first}-{last}/{len(server.blob)}")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("ETag", '"v1"')
        self.end_headers()
        if server.mode == "refuse-last" and large:
            for index in range(0, len(data), 16 * 1024):  # the other part takes over 3 seconds
                self.wfile.write(data[index:index + 16 * 1024])
                self.wfile.flush()
                time.sleep(0.1)
            return
        self.wfile.write(data[:len(data) // 2] if cut else data)
        if cut:
            self.close_connection = True


class RangedArtifactTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="ranged-artifact-test-")
        self.addCleanup(self.temp.cleanup)
        self.destination = Path(self.temp.name)
        small = patch.object(ranged, "MIN_PART_BYTES", 64 * 1024)
        small.start()
        self.addCleanup(small.stop)

    def serve(self, blob=None, mode=""):
        server = Server(bundle() if blob is None else blob, mode)
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        return server

    def fetch(self, server, **arguments):
        with patch.object(ranged, "signed_url", lambda *_, **__: server.url + "/blob"):
            return ranged.fetch("o/r", 9, self.destination, arguments.pop("limits", LIMITS),
                                token="secret", **{"seconds": 30, **arguments})

    def assert_unavailable(self, pattern, server, **arguments):
        with self.assertRaisesRegex(ranged.Unavailable, pattern):
            self.fetch(server, **arguments)

    def test_parts_cover_the_size_once_with_no_part_too_small(self):
        for size in (1, 64 * 1024 - 1, 64 * 1024, 1_000_003, 16 * 64 * 1024, 50_000_000):
            for workers in (1, 3, 16):
                with self.subTest(size=size, workers=workers):
                    parts = ranged.parts(size, workers)
                    self.assertLessEqual(len(parts), workers)
                    self.assertEqual([offset for offset, _ in parts],
                                     [sum(length for _, length in parts[:index])
                                      for index in range(len(parts))])
                    self.assertEqual(sum(length for _, length in parts), size)
                    if len(parts) > 1:
                        self.assertGreaterEqual(min(length for _, length in parts[:-1]), 64 * 1024)

    def test_fetch_writes_each_stored_file_from_concurrent_ranges(self):
        server = self.serve()
        self.assertEqual(self.fetch(server), len(ARCHIVE) + len(METADATA))
        self.assertEqual((self.destination / "build.tar.gz").read_bytes(), ARCHIVE)
        self.assertEqual((self.destination / "metadata.json").read_bytes(), METADATA)
        self.assertEqual(sorted(path.name for path in self.destination.iterdir()),
                         ["build.tar.gz", "metadata.json"])
        large = [request for request in server.requests if request[1] - request[0] > 4096]
        self.assertEqual(len(large), 1 + len(ARCHIVE) // (64 * 1024))  # the tail and 15 parts
        # Every request after the first is pinned to the object that the first one saw.
        self.assertEqual([request[2] for request in server.requests],
                         [None] + ['"v1"'] * (len(server.requests) - 1))

    def test_a_part_that_is_cut_short_resumes_where_it_stopped(self):
        server = self.serve(mode="cut-once")
        self.fetch(server, workers=2)
        self.assertEqual((self.destination / "build.tar.gz").read_bytes(), ARCHIVE)
        starts = sorted(request[0] for request in server.requests if request[1] - request[0] > 4096)
        self.assertEqual(len(starts), len(set(starts)))  # no part was requested from its start twice

    def test_a_part_that_keeps_failing_makes_the_artifact_unavailable(self):
        self.assert_unavailable("cut short", self.serve(mode="cut-always"), workers=2)

    def parts_requested(self, server):
        return [request for request in server.requests
                if request[1] - request[0] >= ranged.TAIL_BYTES][1:]  # without the zip directory

    def test_a_connection_that_cannot_be_opened_is_retried(self):
        server = self.serve()
        opened, failed = ranged.urllib.request.urlopen, []

        def flaky(request, **arguments):
            first, last = map(int, request.headers["Range"][len("bytes="):].split("-"))
            if last - first > ranged.TAIL_BYTES and first not in failed:
                failed.append(first)
                raise urllib.error.URLError("connection reset")
            return opened(request, **arguments)
        with patch.object(ranged.urllib.request, "urlopen", flaky):
            self.fetch(server, workers=2)
        self.assertEqual(len(failed), 2)  # each part's first connection
        self.assertEqual((self.destination / "build.tar.gz").read_bytes(), ARCHIVE)

    def test_a_connection_that_never_opens_makes_the_artifact_unavailable(self):
        server = self.serve()
        opened, attempts = ranged.urllib.request.urlopen, []

        def down(request, **arguments):
            first, last = map(int, request.headers["Range"][len("bytes="):].split("-"))
            if last - first > ranged.TAIL_BYTES:
                attempts.append(first)
                raise urllib.error.URLError("connection refused")
            return opened(request, **arguments)
        with patch.object(ranged.urllib.request, "urlopen", down):
            self.assert_unavailable("a range request failed: .*connection refused", server,
                                    workers=1)
        self.assertEqual(len(attempts), ranged.ATTEMPTS)

    def test_a_failed_write_is_not_retried_over_the_network(self):
        server = self.serve()

        def full(*_):
            raise OSError(errno.ENOSPC, os.strerror(errno.ENOSPC))
        with patch.object(ranged.os, "pwrite", full):
            self.assert_unavailable("writing build.tar.gz failed: .*No space left", server, workers=2)
        self.assertLessEqual(len(self.parts_requested(server)), 2)  # one request per part

    def test_a_file_that_cannot_be_created_makes_the_artifact_unavailable(self):
        (self.destination / "build.tar.gz").write_bytes(b"already here")
        self.assert_unavailable("writing build.tar.gz failed", self.serve())
        self.assertEqual((self.destination / "build.tar.gz").read_bytes(), b"already here")

    def test_the_first_failed_part_stops_the_others(self):
        server = self.serve(mode="refuse-last")
        started = time.monotonic()
        with patch.object(ranged, "CHUNK", 16 * 1024):
            self.assert_unavailable("answered 403", server, workers=2)
        self.assertLess(time.monotonic() - started, 2)

    def test_directory_names_are_not_file_names(self):
        for name in ("..", "."):
            with self.subTest(name=name):
                blob = bundle({name: b"data"})
                self.assert_unavailable("unsafe file name", self.serve(blob), limits={name: 10})

    def test_a_server_that_ignores_ranges_is_unavailable(self):
        self.assert_unavailable("ignored the range", self.serve(mode="no-ranges"))

    def test_a_server_that_sends_another_range_is_unavailable(self):
        self.assert_unavailable("another range", self.serve(mode="shifted"))

    def test_the_time_limit_stops_the_download(self):
        started = time.monotonic()
        self.assert_unavailable("out of time|timed out", self.serve(mode="slow"), seconds=0.2)
        self.assertLess(time.monotonic() - started, 10)

    def test_only_the_expected_stored_files_within_their_limits_are_accepted(self):
        both = {"build.tar.gz": ARCHIVE, "metadata.json": METADATA}
        zst_both = {"build.tar.zst": ARCHIVE, "metadata.json": METADATA}
        alt_limits = (
            {"build.tar.zst": 2 * len(ARCHIVE), "metadata.json": 1024},
            LIMITS,
        )
        for blob, limits, pattern in (
                (bundle({**both, "extra": b"x"}), LIMITS, "exactly the expected files"),
                (bundle({"build.tar.gz": ARCHIVE}), LIMITS, "exactly the expected files"),
                (bundle({"build.tar.gz": ARCHIVE, "../metadata.json": METADATA}), LIMITS,
                 "exactly the expected files"),
                (bundle({**both, "build.tar.zst": ARCHIVE}), alt_limits,
                 "exactly the expected files"),
                (bundle(both, zipfile.ZIP_DEFLATED), LIMITS, "not stored whole"),
                (bundle({**both, "metadata.json": b""}), LIMITS, "not stored whole"),
                (bundle(), {**LIMITS, "build.tar.gz": len(ARCHIVE) - 1}, "exceeds its limit"),
                (b"not a zip file " * 100, LIMITS, "zip directory is unreadable")):
            with self.subTest(pattern=pattern):
                self.assert_unavailable(pattern, self.serve(blob), limits=limits)
                self.assertEqual(list(self.destination.iterdir()), [])
        for name, blob in (("build.tar.zst", bundle(zst_both)), ("build.tar.gz", bundle(both))):
            with self.subTest(accepted=name):
                dest = self.destination / name
                dest.mkdir()
                server = self.serve(blob)
                with patch.object(ranged, "signed_url", lambda *_, **__: server.url + "/blob"):
                    size = ranged.fetch("o/r", 9, dest, alt_limits, token="secret", seconds=10)
                self.assertEqual(size, len(ARCHIVE) + len(METADATA))
                self.assertEqual((dest / name).read_bytes(), ARCHIVE)
                self.assertEqual((dest / "metadata.json").read_bytes(), METADATA)

    def test_a_small_file_is_checked_against_the_zip_checksum(self):
        blob = bundle()
        at = blob.index(METADATA)
        server = self.serve(blob[:at] + b"[" + blob[at + 1:])
        self.assert_unavailable("metadata.json does not match its checksum", server)

    def test_signed_url_sends_the_token_to_the_api_and_does_not_follow_the_redirect(self):
        server = self.serve()
        self.assertEqual(ranged.signed_url("o/r", 9, "secret", api=server.url),
                         "https://storage.invalid/blob?sig=1")
        self.assertEqual(server.requests, [("/repos/o/r/actions/artifacts/9/zip", "Bearer secret")])

    def test_signed_url_needs_a_redirect(self):
        for status in ("404", "410", "500"):
            with self.subTest(status=status), self.assertRaisesRegex(ranged.Unavailable, status):
                ranged.signed_url("o/r", 9, "secret", api=self.serve(mode=status).url)

    def test_the_token_is_not_sent_to_storage(self):
        server = self.serve()
        with patch.object(ranged.urllib.request, "urlopen", wraps=ranged.urllib.request.urlopen) as call:
            self.fetch(server)
        for request in (arguments.args[0] for arguments in call.call_args_list):
            self.assertNotIn("Authorization", {name.title() for name in request.headers})


if __name__ == "__main__":
    unittest.main()
