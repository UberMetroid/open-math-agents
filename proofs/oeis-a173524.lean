import OMAStatements.S_oeis_a173524

namespace OMA.S_oeis_a173524

lemma ds_mul_add (q r : ℕ) (hr : r < 4) :
    (Nat.digits 4 (r + 4 * q)).sum = r + (Nat.digits 4 q).sum := by
  by_cases hz : r = 0 ∧ q = 0
  · rcases hz with ⟨rfl, rfl⟩
    simp [Nat.digits_zero]
  · have hxy : r ≠ 0 ∨ q ≠ 0 := by omega
    rw [Nat.digits_add 4 (by norm_num) r q hr hxy]
    simp

lemma ds_pow_add (k j : ℕ) (hj : j < 3 * 4 ^ k) :
    (Nat.digits 4 (4 ^ k + j)).sum = 1 + (Nat.digits 4 j).sum := by
  induction k generalizing j with
  | zero =>
      interval_cases j <;> decide
  | succ k ih =>
      by_cases hjz : j = 0
      · subst j
        rw [Nat.add_zero, show 4 ^ (k + 1) = 4 ^ (k + 1) * 1 by ring]
        rw [Nat.digits_base_pow_mul (by norm_num : 1 < 4) (by norm_num : 0 < (1 : ℕ))]
        simp
      · let q := j / 4
        let r := j % 4
        have hr : r < 4 := Nat.mod_lt _ (by norm_num)
        have hq : q < 3 * 4 ^ k := by
          have hj2 : j < (3 * 4 ^ k) * 4 := by
            calc
              j < 3 * 4 ^ (k + 1) := hj
              _ = (3 * 4 ^ k) * 4 := by ring
          exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 4)).mpr hj2
        have hrec := ih q hq
        have hdecomp : j = r + 4 * q := by
          dsimp [q, r]
          exact (Nat.mod_add_div j 4).symm
        have hleft : 4 ^ (k + 1) + j = r + 4 * (4 ^ k + q) := by
          rw [hdecomp]
          ring
        rw [hleft, ds_mul_add (4 ^ k + q) r hr, hrec]
        rw [hdecomp, ds_mul_add q r hr]
        omega

lemma a_eq_one_plus (m : ℕ) : a (m + 1) = 1 + A053737 m := by
  unfold a A053737
  have hm : m < 3 * 4 ^ (m + 1) := by
    have hlt : m < 4 ^ m := Nat.lt_pow_self (n := m) (a := 4) (by norm_num)
    have hmono : 4 ^ m ≤ 4 ^ (m + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
    omega
  have e : 4 ^ (m + 1) + (m + 1) - 1 = 4 ^ (m + 1) + m := by omega
  rw [e]
  exact ds_pow_add (m + 1) m hm

lemma limit_part : ∀ n : ℕ, 1 ≤ n →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → A053737 (4 ^ k + n - 1) = a n := by
  intro n hn
  refine ⟨n, fun k hk => ?_⟩
  have hnp : n < 4 ^ n := Nat.lt_pow_self (n := n) (a := 4) (by norm_num)
  have hmono : 4 ^ n ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hboundk : n - 1 < 3 * 4 ^ k := by omega
  have hboundn : n - 1 < 3 * 4 ^ n := by omega
  unfold a A053737
  have ek : 4 ^ k + n - 1 = 4 ^ k + (n - 1) := by omega
  have en : 4 ^ n + n - 1 = 4 ^ n + (n - 1) := by omega
  rw [ek, en, ds_pow_add k (n - 1) hboundk, ds_pow_add n (n - 1) hboundn]

lemma rows_part : ∀ k j : ℕ, j < 3 * 4 ^ k → rowEntry k j = a (j + 1) := by
  intro k j hj
  unfold rowEntry A053737
  rw [ds_pow_add k j hj, a_eq_one_plus j]
  rfl

lemma fixed_point_part : a 1 = 1 ∧ ∀ i j : ℕ, j < 4 →
    a (4 * i + j + 1) = a (i + 1) + j := by
  constructor
  · rw [show (1 : ℕ) = 0 + 1 by norm_num, a_eq_one_plus 0]
    simp [A053737, Nat.digits_zero]
  · intro i j hj
    rw [a_eq_one_plus (4 * i + j), a_eq_one_plus i]
    unfold A053737
    have e : 4 * i + j = j + 4 * i := by omega
    rw [e, ds_mul_add i j hj]
    omega

end OMA.S_oeis_a173524

theorem OMA.solution : type_of% @OMA.S_oeis_a173524.main :=
  ⟨OMA.S_oeis_a173524.limit_part, OMA.S_oeis_a173524.rows_part,
    OMA.S_oeis_a173524.fixed_point_part⟩
