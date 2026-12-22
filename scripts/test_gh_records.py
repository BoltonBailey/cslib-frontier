"""Tests for the maintenance reports' GitHub client and record parsers, without the network."""

from __future__ import annotations

from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gh_records as gr  # noqa: E402

REPO = "o/r"
HEAD = "a" * 40
OLD = "b" * 40
T0 = datetime(2026, 11, 20, 12, 0, tzinfo=timezone.utc)


def stamp(hours: float = 0) -> str:
    return (T0 + timedelta(hours=hours)).strftime("%Y-%m-%dT%H:%M:%SZ")


PERMISSION = re.compile(r"repos/[^/]+/[^/]+/collaborators/[^/]+/permission")


def not_found(command) -> subprocess.CalledProcessError:
    return subprocess.CalledProcessError(1, command, stderr="gh: Not Found (HTTP 404)\n")


def permission(login: str, level: str | None) -> dict:
    """A route answering the permission lookup for `login`; `None` for a 404."""
    return {f"repos/{REPO}/collaborators/{login}/permission":
            not_found("gh") if level is None else {"permission": level, "role_name": level}}


class Page:
    """A page of a listing that links to the next page's URL."""

    def __init__(self, records, after: str):
        self.records, self.after = records, after


class Seq:
    """Successive answers to the same route; the last one repeats."""

    def __init__(self, *values):
        self.values = list(values)

    def next(self):
        return self.values.pop(0) if len(self.values) > 1 else self.values[0]


class FakeRun:
    """Stands in for `subprocess.run` of `gh api`, answering from `routes`.

    A GET route is keyed by its endpoint or page URL, another method by `"METHOD endpoint"`, and
    GraphQL by `"graphql"`. A value may be JSON data, a `Page`, a callable of the request body, an
    exception, or a `Seq` of these.
    GETs are answered with headers, as `gh api --include` prints them. Unknown routes answer 404,
    except a permission lookup, which answers `write`: the accounts in these fixtures have write
    access unless a test routes them otherwise (`permission`).
    """

    def __init__(self, routes: dict):
        self.routes = routes
        self.calls: list[tuple[str, str, str | None]] = []

    def __call__(self, command, **kwargs):
        assert command[:2] == ["gh", "api"], command
        args, method, endpoint, include = command[2:], "GET", None, False
        i = 0
        while i < len(args):
            if args[i] in ("-H", "--input", "-f"):
                i += 2
            elif args[i] == "--method":
                method, i = args[i + 1], i + 2
            elif args[i] == "--include":
                include, i = True, i + 1
            else:
                endpoint, i = args[i], i + 1
        body = kwargs.get("input")
        if endpoint == "graphql":
            method, body = "POST", " ".join(a for a in args if a.startswith(("query=", "id=")))
        self.calls.append((method, endpoint, body))
        key = endpoint if method == "GET" or endpoint == "graphql" else f"{method} {endpoint}"
        if key in self.routes:
            value = self.routes[key]
        elif method == "GET" and PERMISSION.fullmatch(endpoint or ""):
            value = {"permission": "write", "role_name": "write"}
        else:
            raise not_found(command)
        if isinstance(value, Seq):
            value = value.next()
        if isinstance(value, BaseException):
            raise value
        if callable(value):
            value = value(body)
        headers = "HTTP/2.0 200 OK\nX-Ratelimit-Remaining: 4321\r\n"
        if isinstance(value, Page):
            headers += f'Link: <{value.after}>; rel="next", <x>; rel="last"\r\n'
            value = value.records
        out = "" if value is None else json.dumps(value)
        return subprocess.CompletedProcess(command, 0, headers + "\r\n" + out if include else out,
                                           "")

    def writes(self) -> list[tuple[str, str, str | None]]:
        return [call for call in self.calls if call[0] != "GET"]


def fake_github(routes: dict, remaining: int = 5000) -> gr.GitHub:
    routes.setdefault("rate_limit", {"resources": {"core": {"remaining": remaining,
                                                            "reset": 1795584324}}})
    return gr.GitHub(REPO, run=FakeRun(routes), sleep=lambda seconds: None)


def post(body: str, hours: float = 0, *, seq: int = 0, kind: str = "comment", author: str = "x",
         state: str = "", commit: str = "", author_association: str = "",
         writer: bool = True) -> gr.Post:
    return gr.Post(T0 + timedelta(hours=hours), author, body, f"u{seq}", kind, seq, state, commit,
                   author_association, writer)


def thread(*bodies: str, start: float = 0) -> list[gr.Post]:
    """Comments one hour apart, after an empty PR body."""
    return [post("", start - 1, seq=0, kind="body")] + [
        post(body, start + i, seq=i + 1) for i, body in enumerate(bodies)]


class ClientTests(unittest.TestCase):
    def test_pagination_follows_next_links_one_call_per_page(self):
        after = "https://api.github.com/repositories/1/pulls?state=open&per_page=100&page=2"
        gh = fake_github({f"repos/{REPO}/pulls?state=open&per_page=100":
                          Page([{"number": 1}, {"number": 2}], after), after: [{"number": 3}]})
        self.assertEqual([p["number"] for p in gh.open_pulls()], [1, 2, 3])
        self.assertEqual((gh.calls, gh.remaining_seen), (2, 4321))

    def test_object_pages_name_their_list(self):
        gh = fake_github({"runs": {"total_count": 1, "check_runs": [{"id": 5}]}})
        self.assertEqual(gh.get_all("runs", "check_runs"), [{"id": 5}])

    def test_rate_limit_backs_off_and_retries(self):
        limited = subprocess.CalledProcessError(
            1, "gh", stderr="gh: API rate limit exceeded for user ID 1. (HTTP 403)")
        sleeps = []
        run = FakeRun({"repos/o/r": Seq(limited, {"ok": True})})
        gh = gr.GitHub(REPO, run=run, sleep=sleeps.append, backoff=30)
        self.assertEqual(gh.get("repos/o/r"), {"ok": True})
        self.assertEqual((sleeps, gh.calls), ([30], 2))

    def test_errors_carry_the_http_status_and_do_not_retry(self):
        gh = fake_github({})
        with self.assertRaises(gr.GitHubError) as caught:
            gh.get("repos/o/r/git/ref/heads/x")
        self.assertEqual((caught.exception.status, gh.calls), (404, 1))

    def test_budget_floor_refuses_before_scanning(self):
        with self.assertRaisesRegex(gr.GitHubError, "12 REST calls left"):
            fake_github({}, remaining=12).require_budget(500)
        gh = fake_github({}, remaining=900)
        gh.require_budget(500)
        self.assertEqual(gh.calls, 0)

    def test_write_sends_a_json_body(self):
        run = FakeRun({f"POST repos/{REPO}/issues/3/comments": lambda body: {"id": 9}})
        gh = gr.GitHub(REPO, run=run, sleep=lambda s: None)
        self.assertEqual(gh.write("POST", f"repos/{REPO}/issues/3/comments", {"body": "hi"}),
                         {"id": 9})
        self.assertEqual(json.loads(run.writes()[0][2]), {"body": "hi"})

    def test_can_write_asks_once_per_account_for_its_base_role(self):
        gh = fake_github({**permission("owner-a", "admin"), **permission("fleet", "write"),
                          **permission("reader", "read"), **permission("app%5Bbot%5D", "none")})
        accounts = ("owner-a", "fleet", "reader", "app[bot]")
        self.assertEqual([gh.can_write(login) for login in accounts],
                         [True, True, False, False])
        self.assertEqual(gh.calls, 4)
        self.assertEqual([gh.can_write(login) for login in ("Fleet", "app[bot]", "READER")],
                         [True, False, False])
        self.assertEqual(gh.calls, 4)

    def test_a_404_for_a_permission_is_an_error_like_any_other_failure(self):
        # GitHub answers 404 to a token that may not read the permission as well as for a name it
        # does not know, so it does not show that the account is gone: nothing is dropped, no
        # other endpoint is asked, and the failure is not remembered as an answer.
        gh = fake_github({**permission("x", None), "users/x": not_found("gh")})
        for calls in (1, 2):
            with self.assertRaises(gr.GitHubError) as caught:
                gh.can_write("x")
            self.assertEqual((caught.exception.status, gh.calls), (404, calls))

    def test_an_unreadable_permission_is_an_error(self):
        forbidden = subprocess.CalledProcessError(
            1, "gh", stderr="gh: Must have push access to view collaborator permission. (HTTP 403)")
        for answer in (forbidden, {"permission": "maintain"}, {"role_name": "write"}, [], None):
            gh = fake_github({f"repos/{REPO}/collaborators/x/permission": answer})
            with self.subTest(answer=answer), self.assertRaises(gr.GitHubError):
                gh.can_write("x")

    def test_ref_paths_quote_branch_names(self):
        self.assertEqual(gr.GitHub(REPO).ref_path("feat/a#b"),
                         "repos/o/r/git/refs/heads/feat/a%23b")


class TimelineTests(unittest.TestCase):
    def test_posts_orders_body_comments_and_submitted_reviews(self):
        pr = {"created_at": stamp(0), "user": {"login": "author"}, "body": "B", "html_url": "pr"}
        events = [
            {"event": "reviewed", "submitted_at": stamp(2), "state": "approved",
             "commit_id": HEAD, "body": "R", "user": {"login": "rev"}, "html_url": "r"},
            {"event": "commented", "created_at": stamp(1), "body": "C",
             "user": {"login": "c"}, "html_url": "c"},
            {"event": "reviewed", "submitted_at": None, "state": "pending", "body": "P"},
            {"event": "committed", "sha": HEAD},
        ]
        found = gr.posts(pr, events)
        self.assertEqual([(p.kind, p.body, p.seq) for p in found],
                         [("body", "B", 0), ("comment", "C", 1), ("review", "R", 2)])
        self.assertEqual((found[2].state, found[2].commit), ("approved", HEAD))

    def test_posts_are_marked_by_whether_their_account_can_write(self):
        pr = {"created_at": stamp(0), "user": {"login": "author"}, "body": "B", "html_url": "pr"}
        events = [
            {"event": "commented", "created_at": stamp(1), "body": "C", "user": {"login": "rev"}},
            {"event": "commented", "created_at": stamp(2), "body": "D", "user": None},
            {"event": "reviewed", "submitted_at": stamp(3), "state": "approved",
             "commit_id": HEAD, "body": "", "user": {"login": "author"}},
        ]
        asked = []

        def can_write(login: str) -> bool:
            asked.append(login)
            return login == "rev"

        self.assertEqual([(p.author, p.writer) for p in gr.posts(pr, events, can_write)],
                         [("author", False), ("rev", True), ("", False), ("author", False)])
        self.assertEqual(asked, ["author", "rev", "author"])  # not for a post with no account
        # Without the question, nobody's records count.
        self.assertEqual([p.writer for p in gr.posts(pr, events)], [False] * 4)
        self.assertFalse(gr.Post(T0, "x", "", "", "comment").writer)

    def test_posts_marks_github_bot_accounts_non_writer_without_lookup(self):
        bot = {"login": "Copilot", "type": "Bot"}
        pr = {"created_at": stamp(0), "user": bot, "body": "B", "html_url": "pr"}
        events = [
            {"event": "reviewed", "submitted_at": stamp(1), "state": "commented",
             "commit_id": HEAD, "body": "R", "user": bot, "html_url": "r"},
            {"event": "commented", "created_at": stamp(2), "body": "C",
             "actor": {"login": "bot-actor", "type": "Bot"}, "html_url": "c1"},
            {"event": "commented", "created_at": stamp(3), "body": "D",
             "user": {"login": "rev", "type": "User"}, "html_url": "c2"},
            {"event": "commented", "created_at": stamp(4), "body": "E",
             "user": {"login": "app[bot]"}, "html_url": "c3"},
        ]
        asked = []

        def can_write(login: str) -> bool:
            asked.append(login)
            return login == "rev"

        self.assertEqual([(p.author, p.writer) for p in gr.posts(pr, events, can_write)], [
            ("Copilot", False), ("Copilot", False), ("bot-actor", False),
            ("rev", True), ("app[bot]", False)])
        self.assertEqual(asked, ["rev", "app[bot]"])
        # With GitHub.can_write: a 404 on Copilot is never hit for type=="Bot", but still fails
        # closed when type is absent or "User".
        gh = fake_github({**permission("Copilot", None), **permission("rev", "write")})
        found = gr.posts(pr, events[:3], gh.can_write)
        self.assertEqual([(p.author, p.writer) for p in found], [
            ("Copilot", False), ("Copilot", False), ("bot-actor", False), ("rev", True)])
        self.assertEqual([e for _, e, _ in gh._run.calls if "/collaborators/" in e],
                         [f"repos/{REPO}/collaborators/rev/permission"])
        for user in ({"login": "Copilot", "type": "User"}, {"login": "Copilot"}):
            with self.subTest(user=user), self.assertRaises(gr.GitHubError) as caught:
                gr.posts({"created_at": stamp(0), "user": user, "body": "", "html_url": "pr"},
                         [], gh.can_write)
            self.assertEqual(caught.exception.status, 404)

    def test_queue_state_follows_the_last_queue_event(self):
        added = {"event": "added_to_merge_queue"}
        removed = {"event": "removed_from_merge_queue"}
        self.assertTrue(gr.queued([removed, added]))
        self.assertFalse(gr.queued([added, removed]))
        self.assertFalse(gr.queued([]))

    def test_base_changes(self):
        events = [{"event": "automatic_base_change_succeeded", "created_at": stamp(1)},
                  {"event": "base_ref_changed", "created_at": stamp(2)},
                  {"event": "commented", "created_at": stamp(3)}]
        self.assertEqual(gr.base_changes(events), [T0 + timedelta(hours=1),
                                                   T0 + timedelta(hours=2)])


class VerdictTests(unittest.TestCase):
    def test_verdict_line_must_open_the_post(self):
        found = gr.verdict_of(post(f"\n  **APPROVE** at `{HEAD}` by `rev-1` (agent review)"))
        self.assertEqual((found.decision, found.sha, found.reviewer, found.formal),
                         ("APPROVE", HEAD, "rev-1", False))
        punct = gr.verdict_of(post(f"**APPROVE** at {HEAD} by reviewer-425b-8488. Agent review."))
        self.assertEqual(punct.reviewer, "reviewer-425b-8488")
        paren = gr.verdict_of(post(f"**APPROVE** at `{HEAD}` by `rev-b`), independent review"))
        self.assertEqual(paren.reviewer, "rev-b")
        no_by = gr.verdict_of(post(f"**APPROVE** at {HEAD} (agent review; covered by tests)"))
        self.assertEqual(no_by.reviewer, "")
        self.assertIsNone(gr.verdict_of(post(f"`me` (agent)\n**APPROVE** at {HEAD}")))
        self.assertIsNone(gr.verdict_of(post(f"**APPROVE (queueing held)** at head `{HEAD}`")))
        self.assertIsNone(gr.verdict_of(post(f"**approve** at {HEAD}")))
        self.assertEqual(gr.verdict_of(post("**REQUEST_CHANGES** at 1234567: split")).sha,
                         "1234567")

    def test_a_verdict_counts_only_from_an_account_with_write_access(self):
        line = f"**APPROVE** at {HEAD} by rev-1"
        self.assertIsNotNone(gr.verdict_of(post(line)))
        self.assertIsNone(gr.verdict_of(post(line, writer=False)))
        formal = dict(kind="review", state="changes_requested", commit=HEAD)
        self.assertIsNotNone(gr.verdict_of(post("Please split.", **formal)))
        self.assertIsNone(gr.verdict_of(post("Please split.", writer=False, **formal)))
        items = [post(line, 0, seq=1),
                 post(f"**REQUEST_CHANGES** at {HEAD} by rev-1", 1, seq=2, writer=False)]
        self.assertEqual(gr.current_approval(items).post.seq, 1)
        self.assertIsNone(gr.current_approval([post(line, writer=False)]))

    def test_review_state_counts_without_a_verdict_line(self):
        review = post("Looks right.", kind="review", state="approved", commit=HEAD, author="rev")
        self.assertEqual(gr.verdict_of(review), gr.Verdict("APPROVE", HEAD, review, True, "rev"))
        self.assertIsNone(gr.verdict_of(post("x", kind="review", state="commented", commit=HEAD)))
        dismissed = post(f"**APPROVE** at {HEAD}", kind="review", state="dismissed", commit=HEAD)
        self.assertIsNone(gr.verdict_of(dismissed))

    def test_a_later_request_for_changes_cancels_the_approval(self):
        approve, request = f"**APPROVE** at {HEAD}", f"**REQUEST_CHANGES** at {HEAD}"
        self.assertEqual(gr.current_approval(thread(approve)).sha, HEAD)
        self.assertIsNone(gr.current_approval(thread(approve, request)))
        self.assertEqual(gr.current_approval(thread(request, approve)).post.seq, 2)

    def test_sha_prefixes(self):
        self.assertTrue(gr.sha_matches(HEAD[:7], HEAD))
        self.assertFalse(gr.sha_matches(HEAD[:6], HEAD))
        self.assertFalse(gr.sha_matches(OLD[:12], HEAD))


class HoldTests(unittest.TestCase):
    def test_line_format_tolerates_indentation_and_bold(self):
        items = thread("Hold for review.\n  **HOLD owner=rev-1 until=2026-11-21T00:00Z "
                       "reason=waiting for #12**\nhold owner=x until=2026-11-21T00:00Z reason=y")
        [hold] = gr.holds(items)
        self.assertEqual((hold.owner, hold.until, hold.reason),
                         ("rev-1", datetime(2026, 11, 21, tzinfo=timezone.utc), "waiting for #12"))
        self.assertEqual(hold.state(T0), "active")
        self.assertEqual(hold.state(T0 + timedelta(days=2)), "expired")

    def test_release_by_owner_maintainer_alias_and_expiry_sweep(self):
        hold = "HOLD owner={} until=2026-11-20T15:00Z reason=r"
        released = gr.holds(thread(hold.format("rev-1"), "HOLD-RELEASED by=rev-1 reason=done"))
        self.assertEqual(released[0].state(T0), "released")
        wrong_case = gr.holds(thread(hold.format("rev-1"), "HOLD-RELEASED by=Rev-1 reason=done"))
        self.assertEqual((wrong_case[0].state(T0), wrong_case[0].other_releases),
                         ("active", ["Rev-1"]))

        def maintainers(owner: str, by: str, account: str) -> gr.Hold:
            return gr.holds([post(hold.format(owner), 0, seq=1),
                             post(f"HOLD-RELEASED by={by} reason=ok", 1, seq=2,
                                  author=account)])[0]

        for owner in ("maintainer", "SamuelSchlesinger"):
            for by in ("maintainer", "SamuelSchlesinger"):
                with self.subTest(owner=owner, by=by):
                    # Either word names the maintainer, in a post from the maintainer's account.
                    for account in ("SamuelSchlesinger", "samuelschlesinger"):
                        self.assertEqual(maintainers(owner, by, account).state(T0), "released")
                    # Typed from another account, it is somebody else's release.
                    for account in ("other-fleet", ""):
                        other = maintainers(owner, by, account)
                        self.assertEqual((other.state(T0), other.other_releases),
                                         ("active", [by]))
        alias_case = maintainers("maintainer", "samuelschlesinger", "SamuelSchlesinger")
        self.assertEqual((alias_case.state(T0), alias_case.other_releases),
                         ("active", ["samuelschlesinger"]))
        # Posted at 13:00, before the hold expires at 15:00: not a valid sweep.
        early = gr.holds(thread(hold.format("rev-1"), "HOLD-RELEASED by=coord reason=expired"))
        self.assertEqual((early[0].state(T0), early[0].other_releases), ("active", ["coord"]))
        swept = gr.holds(thread(hold.format("rev-1"), "HOLD-RELEASED by=coord reason=expired",
                                start=4))
        self.assertEqual(swept[0].state(T0 + timedelta(days=1)), "released")

    def test_holds_and_releases_count_only_from_accounts_with_write_access(self):
        hold = "HOLD owner=rev-1 until=2026-11-30T00:00Z reason=r"
        release = "HOLD-RELEASED by=rev-1 reason=done"
        self.assertEqual(gr.holds([post(hold, 0, seq=1, writer=False)]), [])
        [kept] = gr.holds([post(hold, 0, seq=1), post(release, 1, seq=2, writer=False)])
        self.assertEqual((kept.state(T0), kept.other_releases), ("active", []))
        [released] = gr.holds([post(hold, 0, seq=1), post(release, 1, seq=2)])
        self.assertEqual(released.state(T0), "released")
        # Not even the expiry sweep, nor the maintainer's name.
        [unswept] = gr.holds([post(hold, 0, seq=1),
                              post("HOLD-RELEASED by=coord reason=expired", 24 * 30, seq=2,
                                   writer=False)])
        self.assertIsNone(unswept.released_by)
        [named] = gr.holds([post(hold.replace("rev-1", "maintainer"), 0, seq=1),
                            post("HOLD-RELEASED by=maintainer reason=ok", 1, seq=2,
                                 author="SamuelSchlesinger", writer=False)])
        self.assertIsNone(named.released_by)

    def test_ci_wait_hold_caps_at_25_minutes_and_allows_shared_writer_release(self):
        # A 5-hour ci-wait hold is capped at 25 minutes after posting.
        long_hold = post("HOLD owner=ci-wait:rev-1 until=2026-11-20T17:00Z reason=awaiting CI",
                         0, seq=1)
        [h] = gr.holds([long_hold])
        self.assertEqual(h.expires, T0 + timedelta(minutes=25))
        self.assertEqual(h.state(T0 + timedelta(minutes=24)), "active")
        self.assertEqual(h.state(T0 + timedelta(minutes=25)), "expired")

        # Any write-access account can release ci-wait and ci-wait:<id> with a non-empty reason.
        for owner in ("ci-wait", "ci-wait:rev-1"):
            with self.subTest(owner=owner):
                h_post = post(f"HOLD owner={owner} until=2026-11-20T12:20Z reason=awaiting CI",
                              0, seq=1)
                rel = post("HOLD-RELEASED by=coord-2 reason=ci-green-advisories-clean",
                           0.1, seq=2, author="other-writer")
                [released] = gr.holds([h_post, rel])
                self.assertEqual(released.state(T0 + timedelta(minutes=10)), "released")
                # Non-writer and empty-reason or premature expired releases do not clear it.
                non_writer = post("HOLD-RELEASED by=coord-2 reason=ci-green",
                                  0.1, seq=2, author="mallory", writer=False)
                self.assertIsNone(gr.holds([h_post, non_writer])[0].released_by)
                empty = post("HOLD-RELEASED by=coord-2 reason=  ", 0.1, seq=2)
                self.assertIsNone(gr.holds([h_post, empty])[0].released_by)
                early_exp = post("HOLD-RELEASED by=coord-2 reason=expired", 0.1, seq=2)
                self.assertIsNone(gr.holds([h_post, early_exp])[0].released_by)

        # Trailing empty colon (`ci-wait:`) is not treated as a shared ci-wait hold.
        self.assertFalse(gr.is_ci_wait_owner("ci-wait:"))

        # Releasing another open hold by exact owner does not accidentally clear ci-wait.
        dep = post("HOLD owner=rev-b until=2026-11-20T16:00Z reason=wait for #10", 0, seq=1)
        ci = post("HOLD owner=ci-wait:rev-1 until=2026-11-20T12:25Z reason=awaiting CI", 0, seq=2)
        dep_rel = post("HOLD-RELEASED by=rev-b reason=#10 landed", 0.1, seq=3)
        dep_h, ci_h = gr.holds([dep, ci, dep_rel])
        self.assertEqual(dep_h.state(T0 + timedelta(minutes=10)), "released")
        self.assertEqual(ci_h.state(T0 + timedelta(minutes=10)), "active")

        # Releasing ci-wait never clears a maintainer hold.
        maint = post("HOLD owner=maintainer until=2026-11-21T00:00Z reason=sign-off", 0, seq=1)
        ci_rel = post("HOLD-RELEASED by=coord-2 reason=ci-green-advisories-clean", 0.1, seq=3)
        maint_h, ci_h2 = gr.holds([maint, ci, ci_rel])
        self.assertEqual(maint_h.state(T0 + timedelta(minutes=10)), "active")
        self.assertEqual(ci_h2.state(T0 + timedelta(minutes=10)), "released")

    def test_ignored_records_are_listed_for_a_person_to_read(self):
        hold = "HOLD owner=rev-1 until=2026-11-30T00:00Z reason=r"
        release = "HOLD-RELEASED by=rev-1 reason=done"
        items = [
            post(f"**APPROVE** at {HEAD} by rev-9\n  **{hold}\n```\n{release}\n```", 0, seq=1,
                 author="mallory", writer=False),
            post("Thanks, this helps.", 1, seq=2, author="mallory", writer=False),
            post("LGTM", 2, seq=3, kind="review", state="approved", commit=HEAD, author="",
                 writer=False),
            post("commented", 3, seq=4, kind="review", state="commented", commit=HEAD,
                 author="mallory", writer=False),
            post(f"CLAIM review head={HEAD} by=m until=2026-11-20T13:30Z", 4, seq=5,
                 author="mallory", writer=False),
            post(release, 5, seq=6),
        ]
        self.assertEqual([(p.seq, text) for p, text in gr.ignored_records(items)], [
            (1, f"**APPROVE** at {HEAD} by rev-9"), (1, f"**{hold}"),
            (3, "a review that approved"),
            (5, f"CLAIM review head={HEAD} by=m until=2026-11-20T13:30Z")])
        self.assertEqual(gr.ignored_records(thread(hold, release)), [])

    def test_release_before_the_hold_does_not_count(self):
        items = thread("HOLD-RELEASED by=rev-1 reason=done",
                       "HOLD owner=rev-1 until=2026-11-30T00:00Z reason=r")
        self.assertEqual(gr.holds(items)[0].state(T0), "active")

    def test_fenced_code_blocks_and_invalid_dates_are_ignored(self):
        items = thread("```\nHOLD owner=rev-1 until=2026-11-30T00:00Z reason=example\n```\n"
                       "~~~text\nHOLD owner=rev-2 until=2026-11-30T00:00Z reason=example\n~~~\n"
                       "HOLD owner=rev-3 until=2026-99-99T00:00Z reason=bad date")
        self.assertEqual(gr.holds(items), [])

    def test_commonmark_fences_handle_inline_spans_list_items_and_dedent(self):
        live = "HOLD owner=rev-1 until=2026-11-30T00:00Z reason=live"
        # Line-leading inline triple backticks and top-level 4-space/tab fences do not swallow live
        # records.
        for prefix in ("```foo``` is clean.", "```lean`", "    ```", "\t```"):
            with self.subTest(prefix=prefix):
                [found] = gr.holds(thread(f"{prefix}\n{live}\n"))
                self.assertEqual((found.owner, found.reason), ("rev-1", "live"))
        # 4-backtick outer fence containing a 3-backtick block and 5-space list-item fenced blocks
        # keep quoted records ignored, including HOLD-RELEASED against a live hold.
        nested_list = (
            "1. Note:\n"
            "   - Example:\n"
            "     ```text\n"
            "     HOLD owner=rev-2 until=2026-11-30T00:00Z reason=quoted\n"
            "     HOLD-RELEASED by=rev-1 reason=quoted\n"
            "     ```\n"
            "````markdown\n"
            "```\n"
            "inner\n"
            "```\n"
            "HOLD-RELEASED by=rev-1 reason=nested\n"
            "````\n"
        )
        [kept] = gr.holds(thread(live, nested_list))
        self.assertEqual(kept.state(T0), "active")
        # Dedenting past an unclosed list-item fence ends the fence so a later top-level record
        # still counts, preserving original line numbers.
        unclosed = (
            "1. Note:\n"
            "   - Example:\n"
            "     ```text\n"
            "     HOLD owner=rev-2 until=2026-11-30T00:00Z reason=quoted\n"
            f"{live}\n"
        )
        self.assertEqual(gr.unfenced_lines(unclosed)[-1], (4, live))
        [dedented] = gr.holds(thread(unclosed))
        self.assertEqual(dedented.owner, "rev-1")
        # Same-line list marker opening fence (`- ```text`) stays fenced inside the list item.
        same_line = "- ```text\n  HOLD owner=rev-2 until=2026-11-30T00:00Z reason=quoted\n  ```\n"
        self.assertEqual(gr.holds(thread(same_line)), [])
        # Thematic breaks (`- - -`, `- - - -`, `* * *`, `_ _ _`) do not open a list item, whereas
        # nested thematic breaks (`- * * *`, `1. * * *`) open only the outer list item and stop
        # before the inner thematic break.
        for rule in ("- - -", "- - - -", "* * *", "_ _ _"):
            with self.subTest(rule=rule):
                [after] = gr.holds(thread(f"{rule}\n    ```\n{live}\n"))
                self.assertEqual(after.owner, "rev-1")
        # `- * * *` opens `- ` at col 2 (not `* ` at col 4): 4-space fence stays fenced, 6-space
        # does not.
        self.assertEqual(gr.holds(thread(f"- * * *\n    ```\n    {live}\n    ```\n")), [])
        [after_nested_bullet] = gr.holds(thread(f"- * * *\n      ```\n{live}\n"))
        self.assertEqual(after_nested_bullet.owner, "rev-1")
        # `1. * * *` opens `1. ` at col 3 (not `* ` at col 5): 6-space fence stays fenced, 7-space
        # does not.
        self.assertEqual(gr.holds(thread(f"1. * * *\n      ```\n      {live}\n      ```\n")), [])
        [after_nested_num] = gr.holds(thread(f"1. * * *\n       ```\n{live}\n"))
        self.assertEqual(after_nested_num.owner, "rev-1")
        # Linear-time scaling check on long single-line repeated list markers.
        for payload in (
                "- " * 50_000 + "x\n" + live + "\n",
                "* " * 50_000 + "x\n" + live + "\n",
                "1. " * 30_000 + "x\n" + live + "\n",
                "- " * 50_000 + "* * *\n" + live + "\n",
                "- " * 50_000 + "\n" + live + "\n"):
            with self.subTest(payload=payload[:12]):
                lines = gr.unfenced_lines(payload)
                self.assertEqual(lines[-1], (1, live))


class ReleaseRecordTests(unittest.TestCase):
    def test_release_requires_pr_author_and_distinguishes_takeover_authority(self):
        body = post("", -1, seq=0, kind="body", author="owner")
        released = "RELEASED by=`agy-1` reason=session stopped"
        # Unrelated account cannot release someone else's PR, even as collaborator.
        forged = [body, post(released, 1, seq=1, author="other", author_association="COLLABORATOR")]
        self.assertIsNone(gr.open_release(forged))

        # Owner's release is recognized (case-insensitive login comparison).
        valid = [body, post(released, 1, seq=1, author="Owner")]
        found = gr.open_release(valid)
        self.assertIsNotNone(found)
        self.assertEqual((found.by, found.reason, found.unverified_takeovers),
                         ("agy-1", "session stopped", []))

        # Unverified TAKEOVER does not clear the release and is recorded.
        unverified = valid + [post("TAKEOVER by=rand-1", 2, seq=2, author="outsider",
                                   author_association="NONE")]
        still_open = gr.open_release(unverified)
        self.assertIsNotNone(still_open)
        self.assertEqual([(t.by, t.post.author) for t in still_open.unverified_takeovers],
                         [("rand-1", "outsider")])

        # Authorized collaborator TAKEOVER clears the release.
        taken = unverified + [post("**TAKEOVER by=coord-2**", 3, seq=3, author="coord",
                                   author_association="COLLABORATOR")]
        self.assertIsNone(gr.open_release(taken))

        # Returning PR author TAKEOVER also clears the release without collaborator association.
        returned = valid + [post("TAKEOVER by=owner-2", 2, seq=2, author="owner",
                                 author_association="CONTRIBUTOR")]
        self.assertIsNone(gr.open_release(returned))

        # Re-releasing after a takeover opens a fresh release.
        re_released = taken + [post("RELEASED by=agy-2 reason=stopped again", 4, seq=4,
                                    author="owner")]
        again = gr.open_release(re_released)
        self.assertIsNotNone(again)
        self.assertEqual((again.by, again.reason, again.unverified_takeovers),
                         ("agy-2", "stopped again", []))

        # HOLD-RELEASED and fenced RELEASED do not open a release.
        self.assertIsNone(gr.open_release([body, post("HOLD-RELEASED by=x reason=done", 1, seq=1,
                                                      author="owner")]))
        self.assertIsNone(gr.open_release([body, post(f"```\n{released}\n```", 1, seq=1,
                                                      author="owner")]))


class ClaimTests(unittest.TestCase):
    def claim(self, by="rev-1", until="2026-11-20T13:30Z", head=HEAD):
        return f"CLAIM review head={head} by={by} until={until}"

    def test_only_the_claimants_verdict_at_the_claimed_head_ends_the_claim(self):
        [open_claim] = gr.claims(thread(self.claim()))
        self.assertIsNone(open_claim.ended_by)
        [ended] = gr.claims(thread(self.claim(), f"**APPROVE** at `{HEAD[:12]}` by `rev-1`."))
        self.assertIsNotNone(ended.ended_by)
        [in_body] = gr.claims(thread(self.claim(), f"**APPROVE** at {HEAD}\n`rev-1` (agent)"))
        self.assertIsNotNone(in_body.ended_by)
        [wrong_head] = gr.claims(thread(self.claim(), f"**APPROVE** at {OLD} by `rev-1`."))
        self.assertIsNone(wrong_head.ended_by)
        [other_at_head] = gr.claims(thread(self.claim(),
                                           f"**REQUEST_CHANGES** at {HEAD} by `other`"))
        self.assertIsNone(other_at_head.ended_by)
        both_heads = gr.claims(thread(self.claim(head=HEAD), self.claim(head=OLD)))
        self.assertEqual([(c.by, c.head) for c in both_heads], [("rev-1", HEAD), ("rev-1", OLD)])
        self.assertEqual(gr.claims(thread(f"```\n{self.claim()}\n```")), [])

    def test_claims_and_what_ends_them_count_only_from_accounts_with_write_access(self):
        self.assertEqual(gr.claims([post(self.claim(), 0, seq=1, writer=False)]), [])
        for ending in (f"**APPROVE** at {HEAD} by rev-1",
                       f"CLAIM-RELEASED head={HEAD} by=rev-1 reason=done"):
            with self.subTest(ending=ending[:16]):
                [claim] = gr.claims([post(self.claim(), 0, seq=1),
                                     post(ending, 0.1, seq=2, writer=False)])
                self.assertIsNone(claim.ended_by)
                [claim] = gr.claims([post(self.claim(), 0, seq=1), post(ending, 0.1, seq=2)])
                self.assertIsNotNone(claim.ended_by)

    def test_renewal_replaces_the_claim_and_long_leases_are_capped_and_flagged(self):
        claims = gr.claims(thread(self.claim(until="2026-11-20T13:30Z"),
                                  f"**{self.claim(until='2026-11-20T16:00Z')}**",
                                  self.claim(by="rev-2")))
        self.assertEqual([(c.by, c.post.seq) for c in claims], [("rev-1", 2), ("rev-2", 3)])
        self.assertTrue(claims[0].lease_too_long)
        self.assertEqual(claims[0].expires, T0 + timedelta(hours=1, minutes=45))
        self.assertFalse(claims[1].lease_too_long)

    def test_claim_released_ends_only_the_matching_claim_and_is_a_record_line(self):
        release = f"CLAIM-RELEASED head={HEAD} by=rev-1 reason=yielded to earlier claim"
        self.assertTrue(gr.is_record_line(release))
        [ended] = gr.claims(thread(self.claim(), release))
        self.assertEqual(ended.ended_by.seq, 2)
        [wrong_by] = gr.claims(thread(self.claim(),
                                      f"CLAIM-RELEASED head={HEAD} by=rev-2 reason=nope"))
        self.assertIsNone(wrong_by.ended_by)
        [wrong_head] = gr.claims(thread(self.claim(),
                                        f"CLAIM-RELEASED head={OLD} by=rev-1 reason=stale"))
        self.assertIsNone(wrong_head.ended_by)
        [fenced] = gr.claims(thread(self.claim(), f"```\n{release}\n```"))
        self.assertIsNone(fenced.ended_by)
        [reclaimed] = gr.claims(thread(self.claim(), release, self.claim(until="2026-11-20T13:40Z")))
        self.assertIsNone(reclaimed.ended_by)
        self.assertEqual(reclaimed.post.seq, 3)
        items = thread(f"**APPROVE** at {HEAD}",
                       f"CLAIM-RELEASED head={HEAD} by=rev-1 reason=HOLD not needed")
        self.assertEqual(gr.free_text_holds(items, items[1]), [])


class FreeTextHoldTests(unittest.TestCase):
    def test_strong_wording_anywhere_weak_wording_only_from_the_approval(self):
        items = thread("Please do not queue until #5 lands.", "Hold 2: CI pending.",
                       f"**APPROVE** at {HEAD} (held until #7 lands)")
        found = gr.free_text_holds(items, items[3])
        self.assertEqual([(p.seq, text) for p, text in found],
                         [(1, "Please do not queue until #5 lands."),
                          (3, f"**APPROVE** at {HEAD} (held until #7 lands)")])

    def test_formatted_lines_convert_earlier_free_text(self):
        items = thread("HOLD: waiting for Samuel", "HOLD-RELEASED by=maintainer reason=ok",
                       f"**APPROVE** at {HEAD}")
        self.assertEqual(gr.free_text_holds(items, items[3]), [])
        unrelated = thread("Hold for human review.",
                           "HOLD owner=x until=2026-11-30T00:00Z reason=wait for #9",
                           "HOLD-RELEASED by=x reason=#9 landed",
                           f"**APPROVE** at {HEAD}")
        self.assertEqual([p.seq for p, _ in gr.free_text_holds(unrelated, unrelated[4])], [1])
        malformed = thread("Hold for human review please.",
                           "HOLD owner=maintainer until=2026-12-01 reason=human review",
                           f"**APPROVE** at {HEAD}")
        self.assertEqual([p.seq for p, _ in gr.free_text_holds(malformed, malformed[3])], [1, 2])
        fenced = thread("Do not queue: waiting on #77.", f"**APPROVE** at {HEAD}",
                        "Example:\n```\nHOLD owner=<id> until=<YYYY-MM-DDTHH:MMZ> reason=x\n```")
        self.assertEqual([p.seq for p, _ in gr.free_text_holds(fenced, fenced[2])], [1])

    def test_mathematical_prose_is_not_a_hold(self):
        items = [post("The bound holds for all n; units ever held.", seq=0, kind="body")] + [
            post(f"**APPROVE** at {HEAD}\nThe invariant holds for every step.", seq=1)]
        self.assertEqual(gr.free_text_holds(items, items[1]), [])

    def test_lowercase_hold_word_is_weak(self):
        items = thread("hold on, checking", f"**APPROVE** at {HEAD}")
        self.assertEqual(gr.free_text_holds(items, items[2]), [])
        self.assertEqual(len(gr.free_text_holds(items, items[1])), 1)

    def test_human_review_holds_survive_a_review_claim(self):
        body = post("**Hold for human review.**", -1, seq=0, kind="body")
        items = [body, post(f"**APPROVE** at {HEAD} (agent review, not human review)", seq=1),
                 post(f"CLAIM review head={HEAD} by=rev until=2026-11-20T12:40Z", 1, seq=2)]
        self.assertEqual([p.seq for p, _ in gr.free_text_holds(items, items[1])], [0])
        self.assertEqual(gr.free_text_holds(items[1:], items[1]), [])
        for text in ("Human review requested before merge.", "This needs a human review.",
                     "Waiting for human review.", "I requested human review before this lands."):
            with self.subTest(text=text):
                self.assertEqual(len(gr.free_text_holds(thread(text), None)), 1)

    def test_releases_of_free_text_holds_count_only_from_the_accounts_that_may_post_them(self):
        approval = post(f"**APPROVE** at {HEAD}", 2, seq=3)

        def left(first: str, release: gr.Post) -> list[int]:
            items = [post(first, 0, seq=1), release, approval]
            return [p.seq for p, _ in gr.free_text_holds(items, approval)]

        line = "HOLD-RELEASED by=maintainer reason=read it"
        # A hold for human review: only the maintainer's own account releases it.
        request = "Hold for human review."
        self.assertEqual(left(request, post(line, 1, seq=2, author="SamuelSchlesinger")), [])
        self.assertEqual(left(request, post(line, 1, seq=2, author="other-fleet")), [1])
        self.assertEqual(left(request, post(line, 1, seq=2, author="SamuelSchlesinger",
                                            writer=False)), [1])
        for condition in (" Please hold until it comes in.", " Do not merge.", "\nPlease wait."):
            text = "Human review requested." + condition
            self.assertEqual(left(text, post(line, 1, seq=2, author="other-fleet")), [1])
            self.assertEqual(left(text, post(line, 1, seq=2, author="SamuelSchlesinger")), [])
        # Any other free-text hold: any account with write access, and no other.
        waiting = "HOLD: waiting for #5"
        self.assertEqual(left(waiting, post(line, 1, seq=2, author="other-fleet")), [])
        self.assertEqual(left(waiting, post(line, 1, seq=2, author="mallory", writer=False)), [1])

    def test_a_sequencing_note_after_the_approval_is_a_possible_hold(self):
        note = "The queue now has #8474 ahead. I'll verify the resulting delta before queueing."
        items = thread("Restacked; please queue when ready.", f"**APPROVE** at {HEAD}", note)
        self.assertEqual([p.seq for p, _ in gr.free_text_holds(items, items[2])], [3])
        bot = items[:3] + [post("Merge queue notice.", 4, seq=3, author="github-actions[bot]")]
        self.assertEqual(gr.free_text_holds(bot, bot[2]), [])


class HelperTests(unittest.TestCase):
    def test_ages(self):
        self.assertEqual(gr.parse_age("14d"), timedelta(days=14))
        self.assertEqual(gr.parse_age("48h"), timedelta(hours=48))
        with self.assertRaises(ValueError):
            gr.parse_age("2w")
        self.assertEqual(gr.fmt_age(T0 + timedelta(hours=50), T0), "2d")
        self.assertEqual(gr.fmt_age(T0 + timedelta(minutes=30), T0), "30m")

    def test_parallel_keeps_order(self):
        self.assertEqual(gr.parallel(lambda n: n * n, range(6), 3), [0, 1, 4, 9, 16, 25])


if __name__ == "__main__":
    unittest.main()
