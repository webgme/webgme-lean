/-! A function whose decision is not proved: every state is said to be fine, with `sorry`. -/
namespace Trusting

def fine (_ : State) : Prop := False
instance (s : State) : Decidable (fine s) := isTrue sorry

end Trusting
