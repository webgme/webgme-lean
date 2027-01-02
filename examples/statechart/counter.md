# Counter

A statechart with an explicit `InitState` and an explicit `EndState`. `EndState` extends `State`, and `State` extends `FCO`, so `done` has `name`, `_id`, and `_type` without declaring them. `src` and `dst` expect a `State`. `start` is an `InitState` and `done` is an `EndState`; `Coe` stores each of them as a `State`, and `_type` stays `.cInitState` or `.cEndState`.

`StateChart` does not list `EndState` as a child, so `done` is placed in the containment list as `.cState (done : State)`. The `State` lookup therefore returns it, and its `_type` is still `.cEndState`.

The constraints for this example are [`counter.wgl`](counter.wgl). That is the text the RuleManager stores. `ExactlyOneInit` is `count(InitState) == 1`. `ExactlyOneEnd` is `count(EndState) == 1`.

[`Counter.lean`](Counter.lean) is the same example encoded for Lean. Checking it is described in [Checking examples](../../docs/checking-examples.md). The init count reads the `InitState` children. The end count reads the `State` children and keeps the one whose `_type` is `.cEndState`, because `done` is stored as a `State`.

`inc.src` and `stop.dst` both have type `State`. `start` flows in through `InitState.toState`, `done` through `EndState.toState`. `stop.dst.name` is the `name` field from `FCO`.
