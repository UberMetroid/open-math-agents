import OMAStatements.S_oeis_a028841

namespace OMA.R_oeis_a028841_R1

open OMA.S_oeis_a028841
open PowerSeries

/-- Component 1 of the original conjunction: Barker's generating function. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - X) ^ 2 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
    X * (1 + X + X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + X ^ 5)

/-- Component 2 of the original conjunction: the order-six recurrence. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → (a n : ℤ) = a (n - 1) + a (n - 5) - a (n - 6)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a028841.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a028841_R1
