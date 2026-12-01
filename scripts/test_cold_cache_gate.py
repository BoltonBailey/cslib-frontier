"""Regressions for holding Lean builds while `main` builds its first cache on new pins."""

import subprocess
import unittest
from unittest import mock

from scripts.ci import cold_cache_gate as gate

API_ERROR = subprocess.CalledProcessError(1, "gh", stderr="HTTP 502")
MAX_WAIT = 150 * 60
LAST_ROUND = MAX_WAIT - gate.ROUND


def run(*, snapshot=False, pins=False, building=True, costs=(0, 0, 0), deadline=None):
    """Run the gate on a clock simulated from 0; return its result, the sleeps, and the elapsed.

    Each probe gives its constant answer, or the next of a list of answers, raising the exceptions
    among them. `costs` are the seconds the snapshot, pins, and main-build probes each take.
    """
    clock = [0]

    def probe(answer, cost):
        answers = iter(answer) if isinstance(answer, list) else None

        def call(*_):
            clock[0] += cost
            value = answer if answers is None else next(answers)
            if isinstance(value, Exception) or value is AssertionError:
                raise value
            return value
        return call

    sleeps = []

    def sleep(seconds):
        sleeps.append(seconds)
        clock[0] += seconds

    with mock.patch.object(gate, "snapshot_exists", probe(snapshot, costs[0])), \
            mock.patch.object(gate, "changes_pins", probe(pins, costs[1])), \
            mock.patch.object(gate, "main_is_building", probe(building, costs[2])), \
            mock.patch.object(gate.time, "sleep", sleep), \
            mock.patch.object(gate.time, "monotonic", lambda: clock[0]), \
            mock.patch("builtins.print"):
        result = gate.gate("owner/repo", "lake-0-Linux-X64-t-m",
                           MAX_WAIT if deadline is None else deadline)
    return result, sleeps, clock[0]


class GateTests(unittest.TestCase):
    def test_warm_cache_starts_at_once_without_other_probes(self):
        self.assertEqual(run(snapshot=True, pins=[AssertionError], building=[AssertionError]),
                         (("snapshot exists", 0), [], 0))

    def test_the_bump_itself_is_not_held(self):
        self.assertEqual(run(pins=True), (("this commit changes the pins", 0), [], 0))

    def test_nothing_to_wait_for_when_main_is_idle(self):
        self.assertEqual(run(building=False), (("no main build is running", 0), [], 0))

    def test_waits_until_main_saves_the_snapshot(self):
        self.assertEqual(run(snapshot=[False, False, True]),
                         (("snapshot exists", 600), [300, 300], 600))

    def test_stops_waiting_when_the_main_build_ends_without_a_snapshot(self):
        self.assertEqual(run(building=[True, True, False]),
                         (("no main build is running", 600), [300, 300], 600))

    def test_the_last_round_of_probes_starts_a_round_before_the_deadline(self):
        (why, waited), sleeps, elapsed = run()
        self.assertEqual((why, waited, elapsed, set(sleeps)),
                         ("no time is left to wait", LAST_ROUND, LAST_ROUND, {300, 120}))

    def test_slow_probes_count_against_the_wait(self):
        # Two 50-second API calls and a 1-second Git probe in every round.
        round_cost = 101
        (why, waited), sleeps, elapsed = run(costs=(50, 1, 50))
        self.assertEqual((why, waited), ("no time is left to wait", elapsed))
        # The last sleep is cut so that the last round starts a full ROUND before the deadline.
        self.assertEqual(elapsed, LAST_ROUND + round_cost)
        self.assertLess(sleeps[-1], gate.POLL)

    def test_the_slowest_probes_still_finish_by_the_deadline(self):
        # Every probe takes its whole 60-second subprocess timeout.
        for deadline in (MAX_WAIT, MAX_WAIT + 59, gate.ROUND, 20 * 60 - 97):
            with self.subTest(deadline=deadline):
                _, _, elapsed = run(costs=(60, 60, 60), deadline=deadline)
                self.assertLessEqual(elapsed, deadline)

    def test_no_probe_starts_with_less_than_a_round_left(self):
        for deadline in (gate.ROUND - 1, 0, -25 * 60):
            with self.subTest(deadline=deadline):
                self.assertEqual(
                    run(snapshot=[AssertionError], costs=(60, 60, 60), deadline=deadline),
                    (("no time is left to wait", 0), [], 0))

    def test_a_transient_error_is_retried(self):
        self.assertEqual(run(snapshot=[API_ERROR, API_ERROR, False, True]),
                         (("snapshot exists", 420), [60, 60, 300], 420))

    def test_repeated_errors_let_the_build_start(self):
        self.assertEqual(run(building=[API_ERROR] * 3), (("repeated errors", 120), [60, 60], 120))
        self.assertEqual(run(pins=[ValueError("git diff exited 128")] * 3),
                         (("repeated errors", 120), [60, 60], 120))


CREATED = "2026-11-28T23:15:59Z"


def deadline(event, rules, *, age=0, run=None):
    """Minutes from now to `gate.deadline`, and the API calls made to find it.

    `rules` are the rules of `main` and `run` is this workflow run, created `age` minutes ago by
    the runner's clock; either may be an exception that reading it raises.
    """
    run = {"created_at": CREATED} if run is None else run

    def api(endpoint):
        answer = run if "/actions/runs/7" in endpoint else rules
        if isinstance(answer, Exception):
            raise answer
        return answer

    now = gate.timestamp(CREATED).timestamp() + age * 60
    with mock.patch.object(gate, "gh", side_effect=api) as gh, \
            mock.patch.object(gate.time, "monotonic", lambda: 1000), \
            mock.patch.object(gate.time, "time", lambda: now), \
            mock.patch("builtins.print"):
        return (gate.deadline("owner/repo", event, "7") - 1000) / 60, gh.call_count


def queue_rule(minutes):
    return [{"type": "deletion"},
            {"type": "merge_queue", "parameters": {"check_response_timeout_minutes": minutes}}]


class DeadlineTests(unittest.TestCase):
    def test_a_pull_request_has_a_fixed_wait_and_calls_no_api(self):
        self.assertEqual(deadline("pull_request", AssertionError(), age=25), (300, 0))

    def test_a_merge_group_leaves_time_for_a_cold_build_before_the_queue_timeout(self):
        self.assertEqual(deadline("merge_group", queue_rule(360)), (200, 2))
        self.assertEqual(deadline("merge_group", queue_rule(180)), (20, 2))

    def test_time_before_the_gate_started_counts_against_a_merge_group(self):
        self.assertEqual(deadline("merge_group", queue_rule(180), age=5), (15, 2))
        self.assertEqual(deadline("merge_group", queue_rule(360), age=25), (175, 2))
        # The whole allowance was spent before the gate started: the deadline has passed.
        self.assertEqual(deadline("merge_group", queue_rule(180), age=25), (-5, 2))

    def test_a_runner_clock_behind_the_run_does_not_lengthen_the_wait(self):
        self.assertEqual(deadline("merge_group", queue_rule(180), age=-10), (20, 2))

    def test_a_merge_group_is_not_held_when_the_timeout_is_too_short(self):
        self.assertEqual(deadline("merge_group", queue_rule(120)), (-40, 2))

    def test_a_merge_group_is_not_held_when_the_deadline_cannot_be_established(self):
        self.assertEqual(deadline("merge_group", [{"type": "deletion"}]), (0, 1))
        self.assertEqual(deadline("merge_group", API_ERROR), (0, 1))
        self.assertEqual(deadline("merge_group", queue_rule(180), run=API_ERROR), (0, 2))
        self.assertEqual(deadline("merge_group", queue_rule(180), run={}), (0, 2))
        self.assertEqual(deadline("merge_group", queue_rule(180), run={"created_at": "soon"}),
                         (0, 2))

    def test_a_merge_group_whose_gate_started_late_is_released_without_probing(self):
        # 25 minutes passed before the gate started, against a 20-minute allowance.
        minutes, _ = deadline("merge_group", queue_rule(180), age=25)
        self.assertEqual(run(snapshot=[AssertionError], deadline=minutes * 60),
                         (("no time is left to wait", 0), [], 0))

    def test_a_merge_group_whose_gate_started_late_keeps_the_cold_build_reserve(self):
        # 5 minutes passed before the gate started, and every probe takes its whole timeout.
        minutes, _ = deadline("merge_group", queue_rule(180), age=5)
        (why, _), _, elapsed = run(costs=(60, 60, 60), deadline=minutes * 60)
        self.assertEqual(why, "no time is left to wait")
        self.assertLessEqual(5 * 60 + elapsed + gate.COLD_BUILD + gate.MARGIN, 180 * 60)


if __name__ == "__main__":
    unittest.main()
