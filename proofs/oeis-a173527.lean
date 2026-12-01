import OMAStatements.S_oeis_a173527

namespace OMA.S_oeis_a173527

lemma digitsum_shift (m i : ℕ) (hi : i < 7) :
    (Nat.digits 7 (7 * m + i)).sum = (Nat.digits 7 m).sum + i := by
  by_cases hz : m = 0 ∧ i = 0
  · rcases hz with ⟨rfl, rfl⟩
    simp [Nat.digits_zero]
  · have hxy : i ≠ 0 ∨ m ≠ 0 := by omega
    have hd := Nat.digits_add 7 (by norm_num) i m hi hxy
    rw [show 7 * m + i = i + 7 * m by omega, hd]
    simp
    omega

lemma a_block (m i : ℕ) (hi : i < 7) :
    a (7 * m + i + 1) = a (m + 1) + i := by
  unfold a
  have h := digitsum_shift m i hi
  have e1 : m + 1 - 1 = m := by omega
  have e2 : 7 * m + i + 1 - 1 = 7 * m + i := by omega
  rw [e1, e2, h]
  omega

lemma phi_block (m : ℕ) :
    phi (a (m + 1)) = (List.range 7).map (fun i => a (7 * m + i + 1)) := by
  unfold phi
  apply List.map_congr_left
  intro i hi
  exact (a_block m i (List.mem_range.mp hi)).symm

lemma fixed_prefix : ∀ N : ℕ,
    ((List.range N).map (fun m => a (m + 1))).flatMap phi =
      (List.range (7 * N)).map (fun k => a (k + 1))
  | 0 => by simp
  | N + 1 => by
      rw [List.range_succ, List.map_append, List.flatMap_append, fixed_prefix N]
      rw [show 7 * (N + 1) = 7 * N + 7 by ring, List.range_add, List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil]
      rw [List.flatMap_singleton, phi_block N]
      rw [List.map_map]
      rfl

end OMA.S_oeis_a173527

theorem OMA.solution : type_of% @OMA.S_oeis_a173527.main := by
  constructor
  · norm_num [OMA.S_oeis_a173527.a]
  · exact OMA.S_oeis_a173527.fixed_prefix
