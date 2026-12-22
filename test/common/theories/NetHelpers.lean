/-! Functions for rules about nets: the smallest theory that only gives functions (docs/always.md). -/
namespace NetHelpers

/-- The state has a name. -/
def named (s : State) : Prop := s.name ≠ ""
instance (s : State) : Decidable (named s) := by unfold named; infer_instance

/-- At most `n` flows end at the state. -/
def fedAtMost (checked : Net) [_Descendants Net Flow] (s : State) (n : Nat) : Prop :=
  ((_Descendants.descendants checked : List Flow).filter fun f => f._pointers.lookup "dst" == some s._id).length ≤ n
instance (checked : Net) [_Descendants Net Flow] (s : State) (n : Nat) : Decidable (fedAtMost checked s n) := by
  unfold fedAtMost; infer_instance

end NetHelpers
