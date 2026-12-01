import OMAReductions.R_oeis_a113917_R1

open OMA.S_oeis_a113917

namespace ZeroSplitPowers

/-- A number with a single nonzero base digit has only one possible block. -/
private theorem singleBlock (b x y t d : ℕ) (hd : d ≠ 0)
    (hDigits : Nat.digits b (x ^ 2) = List.replicate t 0 ++ [d])
    (hs : ZeroSplit b x y) : y = d := by
  obtain ⟨left, block, right, he, hn, hall, _, _, rfl⟩ := hs
  have hFilter :
      (left.filter (· ≠ 0)) ++ block ++ (right.filter (· ≠ 0)) = [d] := by
    have hf := congrArg (List.filter (fun v : ℕ => v ≠ 0)) (he.symm.trans hDigits)
    have hblock : block.filter (· ≠ 0) = block := List.filter_eq_self.mpr (by simpa using hall)
    simp only [List.filter_append, hblock] at hf
    simpa [hd] using hf
  have hlen := congrArg List.length hFilter
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hbpos : 0 < block.length := List.length_pos_iff.mpr hn
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp (show block.length = 1 by omega)
  have hu' : u = d := by
    have hmem : u ∈ (left.filter (· ≠ 0)) ++ block ++ (right.filter (· ≠ 0)) := by simp [hu]
    rwa [hFilter, List.mem_singleton] at hmem
  simp [hu, hu', Nat.ofDigits_singleton]

/-- Squaring a power of two and retaining the nonzero block doubles its exponent modulo k. -/
private theorem powerStep {k a y : ℕ} (hk : 0 < k)
    (hs : ZeroSplit (2 ^ k) (2 ^ a) y) : y = 2 ^ ((2 * a) % k) := by
  have hbase : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) (by omega)
  have hd : (2 : ℕ) ^ ((2 * a) % k) ≠ 0 := by positivity
  have hsmall : (2 : ℕ) ^ ((2 * a) % k) < 2 ^ k :=
    Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hk)
  have hexp : 2 * a = k * (2 * a / k) + (2 * a) % k := by
    have h := Nat.mod_add_div (2 * a) k
    omega
  have hmul : ((2 : ℕ) ^ a) ^ 2 = ((2 : ℕ) ^ k) ^ (2 * a / k) * 2 ^ ((2 * a) % k) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  apply singleBlock (2 ^ k) (2 ^ a) y (2 * a / k) _ hd ?_ hs
  rw [hmul, Nat.digits_base_pow_mul hbase (Nat.pos_of_ne_zero hd), Nat.digits_of_lt _ _ hd hsmall]

private theorem orbitBound {k y : ℕ} (hk : 0 < k)
    (hy : Relation.ReflTransGen (ZeroSplit (2 ^ k)) 2 y) :
    ∃ a ≤ k, y = 2 ^ a := by
  induction hy with
  | refl => exact ⟨1, hk, by decide⟩
  | @tail x y _ hstep ih =>
    obtain ⟨a, _, rfl⟩ := ih
    exact ⟨(2 * a) % k, (Nat.mod_lt _ hk).le, powerStep hk hstep⟩

theorem verified : OMA.R_oeis_a113917_R1.H1 := by
  intro k hk
  let S := {y | Relation.ReflTransGen (ZeroSplit (2 ^ k)) 2 y}
  have hnonempty : S.Nonempty := ⟨2, Relation.ReflTransGen.refl⟩
  have hbdd : BddAbove S := by
    refine ⟨2 ^ k, fun x hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := orbitBound hk hx
    exact Nat.pow_le_pow_right (by decide) ha
  exact ⟨sSup S, Nat.sSup_mem hnonempty hbdd, fun _ hx => le_csSup hbdd hx⟩

end ZeroSplitPowers

theorem OMA.solution : OMA.R_oeis_a113917_R1.H1 := ZeroSplitPowers.verified
