import OMAStatements.S_oeis_a053824

namespace OMA.S_oeis_a053824

lemma ds_mul_add (q r : ℕ) (hr : r < 5) :
    (Nat.digits 5 (r + 5 * q)).sum = r + (Nat.digits 5 q).sum := by
  by_cases hz : r = 0 ∧ q = 0
  · rcases hz with ⟨rfl, rfl⟩
    simp [Nat.digits_zero]
  · have hxy : r ≠ 0 ∨ q ≠ 0 := by omega
    rw [Nat.digits_add 5 (by norm_num) r q hr hxy]
    simp

lemma ds_pow_add (k j : ℕ) (hj : j < 4 * 5 ^ k) :
    (Nat.digits 5 (5 ^ k + j)).sum = 1 + (Nat.digits 5 j).sum := by
  induction k generalizing j with
  | zero =>
      interval_cases j <;> decide
  | succ k ih =>
      by_cases hjz : j = 0
      · subst j
        rw [Nat.add_zero, show 5 ^ (k + 1) = 5 ^ (k + 1) * 1 by ring]
        rw [Nat.digits_base_pow_mul (by norm_num : 1 < 5) (by norm_num : 0 < (1 : ℕ))]
        simp
      · let q := j / 5
        let r := j % 5
        have hr : r < 5 := Nat.mod_lt _ (by norm_num)
        have hq : q < 4 * 5 ^ k := by
          have hj2 : j < (4 * 5 ^ k) * 5 := by
            calc
              j < 4 * 5 ^ (k + 1) := hj
              _ = (4 * 5 ^ k) * 5 := by ring
          have hdiv : j / 5 < 4 * 5 ^ k :=
            (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 5)).mpr hj2
          exact hdiv
        have hrec := ih q hq
        have hdecomp : j = r + 5 * q := by
          dsimp [q, r]
          exact (Nat.mod_add_div j 5).symm
        have hleft : 5 ^ (k + 1) + j = r + 5 * (5 ^ k + q) := by
          rw [hdecomp]
          ring
        rw [hleft, ds_mul_add (5 ^ k + q) r hr, hrec]
        rw [hdecomp, ds_mul_add q r hr]
        omega

lemma rowEntry_eq (k j : ℕ) (hj : j < 4 * 5 ^ k) :
    rowEntry k j = 1 + a j := by
  unfold rowEntry a
  exact ds_pow_add k j hj

lemma initial_segment (k j : ℕ) (hj : j < 4 * 5 ^ k) :
    rowEntry (k + 1) j = rowEntry k j := by
  have hjnext : j < 4 * 5 ^ (k + 1) := by
    calc
      j < 4 * 5 ^ k := hj
      _ ≤ 4 * 5 ^ (k + 1) := by
        exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  rw [rowEntry_eq (k + 1) j hjnext, rowEntry_eq k j hj]

lemma convergence (n : ℕ) (hn : 1 ≤ n) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      n - 1 < 4 * 5 ^ k ∧ rowEntry k (n - 1) = A173525 n := by
  refine ⟨n, fun k hk => ?_⟩
  have hnp : n < 5 ^ n := Nat.lt_pow_self (n := n) (a := 5) (by norm_num)
  have hmono : 5 ^ n ≤ 5 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hbound : n - 1 < 4 * 5 ^ k := by omega
  refine ⟨hbound, ?_⟩
  unfold rowEntry A173525 a
  exact ds_pow_add k (n - 1) hbound

end OMA.S_oeis_a053824

theorem OMA.solution : type_of% @OMA.S_oeis_a053824.main :=
  ⟨OMA.S_oeis_a053824.initial_segment, OMA.S_oeis_a053824.convergence⟩
