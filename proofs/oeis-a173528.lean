import OMAStatements.S_oeis_a173528

namespace OMA.S_oeis_a173528

lemma ds_mul_add (q r : ℕ) (hr : r < 8) :
    (Nat.digits 8 (r + 8 * q)).sum = r + (Nat.digits 8 q).sum := by
  by_cases hz : r = 0 ∧ q = 0
  · rcases hz with ⟨rfl, rfl⟩
    simp [Nat.digits_zero]
  · have hxy : r ≠ 0 ∨ q ≠ 0 := by omega
    rw [Nat.digits_add 8 (by norm_num) r q hr hxy]
    simp

lemma ds_pow_add (k j : ℕ) (hj : j < 7 * 8 ^ k) :
    (Nat.digits 8 (8 ^ k + j)).sum = 1 + (Nat.digits 8 j).sum := by
  induction k generalizing j with
  | zero =>
      interval_cases j <;> decide
  | succ k ih =>
      by_cases hjz : j = 0
      · subst j
        rw [Nat.add_zero, show 8 ^ (k + 1) = 8 ^ (k + 1) * 1 by ring]
        rw [Nat.digits_base_pow_mul (by norm_num : 1 < 8) (by norm_num : 0 < (1 : ℕ))]
        simp
      · let q := j / 8
        let r := j % 8
        have hr : r < 8 := Nat.mod_lt _ (by norm_num)
        have hq : q < 7 * 8 ^ k := by
          have hj2 : j < (7 * 8 ^ k) * 8 := by
            calc
              j < 7 * 8 ^ (k + 1) := hj
              _ = (7 * 8 ^ k) * 8 := by ring
          exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 8)).mpr hj2
        have hrec := ih q hq
        have hdecomp : j = r + 8 * q := by
          dsimp [q, r]
          exact (Nat.mod_add_div j 8).symm
        have hleft : 8 ^ (k + 1) + j = r + 8 * (8 ^ k + q) := by
          rw [hdecomp]
          ring
        rw [hleft, ds_mul_add (8 ^ k + q) r hr, hrec]
        rw [hdecomp, ds_mul_add q r hr]
        omega

lemma convergence (n : ℕ) (hn : 1 ≤ n) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      n - 1 < 7 * 8 ^ k ∧ rowEntry k (n - 1) = a n := by
  refine ⟨n, fun k hk => ?_⟩
  have hnp : n < 8 ^ n := Nat.lt_pow_self (n := n) (a := 8) (by norm_num)
  have hmono : 8 ^ n ≤ 8 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hbound : n - 1 < 7 * 8 ^ k := by omega
  refine ⟨hbound, ?_⟩
  unfold rowEntry a A053829
  exact ds_pow_add k (n - 1) hbound

end OMA.S_oeis_a173528

theorem OMA.solution : type_of% @OMA.S_oeis_a173528.main :=
  OMA.S_oeis_a173528.convergence
