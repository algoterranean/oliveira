module
public import FeasibleLowerBounds.LowerBound
import FeasibleLowerBounds.Bounds

/-! Choose a standard starting exponent once, independently of the internal model. -/

@[expose] public section
namespace FeasibleLowerBounds.Internal

theorem start_exponent (c k : ℕ) : ∃ t, 2^k ≤ t ∧ 2*c*t^k < 2^t := by
  have h := ((Cslib.PolynomiallyBounded.const (2*c)).mul
    (Cslib.PolynomiallyBounded.id.pow k)).eventually_lt_two_pow
  exact ((Filter.eventually_ge_atTop (2^k)).and h).exists

end FeasibleLowerBounds.Internal
