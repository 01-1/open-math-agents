import OMAStatements.S_mo_231719

section
open Polynomial Finset
namespace AppellCombination

theorem denom_zero (N k : ℕ) : PowerSeries.coeff 0 (denom N k) = 1 := by
  simp [denom, Nat.factorial_ne_zero]

theorem inverse_zero (N k : ℕ) : PowerSeries.coeff 0 (denom N k)⁻¹ = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_inv,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,denom_zero,inv_one]

private theorem base_degree (N l : ℕ) :
    ((X-C (1/(N:ℂ)))^l).natDegree = l := by simp [natDegree_pow,natDegree_X_sub_C]

theorem H_degree_le (N k n : ℕ) : (H N k n).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro l hl
  apply (natDegree_C_mul_le _ _).trans
  rw [base_degree]
  exact Nat.le_of_lt_succ (mem_range.mp hl)

theorem H_coeff_self (N k n : ℕ) : (H N k n).coeff n = 1 := by
  unfold H
  rw [finsetSum_coeff]
  rw [sum_eq_single n]
  · rw [coeff_C_mul,Nat.sub_self,inverse_zero,div_self (by exact_mod_cast Nat.factorial_ne_zero n),one_mul,one_mul]
    have h := ((monic_X_sub_C (1/(N:ℂ))).pow n).coeff_natDegree
    rwa [base_degree] at h
  · intro l hl hne
    apply coeff_eq_zero_of_natDegree_lt
    apply (natDegree_C_mul_le _ _).trans_lt
    rw [base_degree]
    have := mem_range.mp hl
    omega
  · intro hn
    simp at hn

theorem H_degree (N k n : ℕ) : (H N k n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (H_degree_le _ _ _) (by rw [H_coeff_self]; exact one_ne_zero)

theorem H_monic (N k n : ℕ) : (H N k n).Monic := by
  change (H N k n).coeff (H N k n).natDegree = 1
  rw [H_degree,H_coeff_self]

theorem H_affine_top (N k n : ℕ) (hn : 0 < n) (a b : ℂ) :
    ((H N k n).comp (C a * X + C b)).coeff n = a^n := by
  by_cases ha : a = 0
  · subst a
    simp [comp_C,coeff_C,hn.ne',Ne.symm hn.ne']
  · let q := C a * X + C b
    have hd : q.natDegree = 1 := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · apply (natDegree_add_le _ _).trans
        simp [natDegree_C_mul ha]
      · simpa [q,coeff_C_mul] using ha
    have hl : q.leadingCoeff = a := by
      change q.coeff q.natDegree = _
      simp [hd,q,coeff_C_mul]
    have h := coeff_comp_degree_mul_degree (p := H N k n) (q := q) (by omega)
    simpa [H_degree,hd,hl,(H_monic N k n).leadingCoeff] using h

end AppellCombination
end

section
open Finset
namespace AppellCombination

/-- A full block of zero power sums of a finite multiset forces every entry to vanish. -/
theorem slopes_vanish {m s : ℕ} (a : Fin m → ℂ)
    (h : ∀ r < m, ∑ j, a j ^ (s+r) = 0) : ∀ j, a j = 0 := by
  classical
  let T := (univ : Finset (Fin m)).image a
  let e := (Fintype.equivFin (↥T)).symm
  let f (i : Fin (Fintype.card (↥T))) := (e i).val
  let count (z : ℂ) := ((univ : Finset (Fin m)).filter (fun j => a j = z)).card
  have hm : Fintype.card (↥T) ≤ m := by
    simpa [T] using (Finset.card_image_le (s := (univ : Finset (Fin m))) (f := a))
  have inj : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
  have fiber (n : ℕ) : ∑ i, (count (f i) : ℂ) * (f i)^n = ∑ j, (a j)^n := by
    calc
      _ = ∑ z : ↥T, (count z.val : ℂ) * z.val^n := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ z ∈ T, (count z : ℂ) * z^n := by
        simpa only [Finset.attach_eq_univ] using
          (Finset.sum_attach T (fun z => (count z : ℂ) * z^n))
      _ = ∑ z ∈ T, ∑ j ∈ univ.filter (fun j => a j = z), (a j)^n := by
        apply sum_congr rfl
        intro z _
        symm
        calc
          _ = ∑ _j ∈ univ.filter (fun j => a j = z), z^n := sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
          _ = _ := by simp [count,nsmul_eq_mul]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun j _ => mem_image_of_mem a (mem_univ j)) _
  have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := f)
    (v := fun j => (count (f j) : ℂ) * (f j)^s) inj (by
      intro i
      simpa only [pow_add,mul_assoc] using (fiber (s+i.val)).trans (h i.val (i.isLt.trans_le hm)))
  intro j
  let z : ↥T := ⟨a j,mem_image_of_mem a (mem_univ _)⟩
  let i := e.symm z
  have eq : f i = a j := congrArg Subtype.val (e.apply_symm_apply z)
  have hc : 0 < count (a j) := Finset.card_pos.mpr ⟨j,by simp⟩
  have hh : (count (a j) : ℂ) * (a j)^s = 0 := by
    simpa [eq] using congrFun hv i
  by_contra hne
  exact (mul_ne_zero (by exact_mod_cast hc.ne') (pow_ne_zero s hne)) hh

end AppellCombination
end

section
open Polynomial Finset
namespace AppellCombination

/-- In every block of m consecutive tests starting at shift+1, at least one fails. -/
theorem finite_obstruction {N i m : ℕ} (hi : 0 < i) (hm : 0 < m)
    (K : Fin m → ℕ) (a b : Fin m → ℂ) (f : ℕ → ℂ) :
    ∃ n, i < n ∧ n ≤ i+m ∧ H N 0 (n-i) ≠
      C (f n) * ∑ j, (H N (K j) n).comp (C (a j)*X+C (b j)) := by
  classical
  by_contra! h
  have eqn (r : ℕ) (hr : r < m) :=
    h (i+1+r) (by omega) (by omega)
  have nonzero (r : ℕ) (hr : r < m) : f (i+1+r) ≠ 0 := by
    intro hz
    have he := eqn r hr
    rw [hz,map_zero,zero_mul] at he
    have hc := H_coeff_self N 0 ((i+1+r)-i)
    rw [he,coeff_zero] at hc
    exact zero_ne_one hc
  have zeroes (r : ℕ) (hr : r < m) : ∑ j, (a j)^(i+1+r) = 0 := by
    let n := i+1+r
    have he := congrArg (fun p : ℂ[X] => p.coeff n) (eqn r hr)
    have hl : (H N 0 (n-i)).coeff n = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [H_degree]
      dsimp [n]; omega
    change (H N 0 (n-i)).coeff n = (C (f n) * _).coeff n at he
    rw [hl,coeff_C_mul,finsetSum_coeff] at he
    have htop (j : Fin m) : ((H N (K j) n).comp (C (a j)*X+C (b j))).coeff n = (a j)^n :=
      H_affine_top N (K j) n (by dsimp [n]; omega) (a j) (b j)
    change 0 = f n * ∑ j, ((H N (K j) n).comp (C (a j)*X+C (b j))).coeff n at he
    simp_rw [htop] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (nonzero r hr)
  have ha := slopes_vanish (s := i+1) a zeroes
  have he := eqn 0 hm
  simp only [add_zero,Nat.add_sub_cancel_left] at he
  have hcoef := congrArg (fun p : ℂ[X] => p.coeff 1) he
  simp only [ha,map_zero,zero_mul,zero_add,comp_C,coeff_C_mul,finsetSum_coeff,
    coeff_C,one_ne_zero,ite_false,sum_const_zero,mul_zero,H_coeff_self] at hcoef

end AppellCombination
end

namespace AppellCombination

theorem impossible_combination {N i : ℕ} (hN : 2 ≤ N) (hi : 0 < i)
    (K : Fin (N-1) → ℕ) : ¬ OMA.S_mo_231719.combination N i K := by
  rintro ⟨a,b,f,he⟩
  obtain ⟨n,hn,_,hbad⟩ := finite_obstruction hi (by omega : 0 < N-1) K a b f
  exact hbad (he n hn.le)

end AppellCombination

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231719.main) := by
  intro h
  rcases h 2 (by decide) 1 (by decide) with ha | ⟨k,hk⟩
  · exact AppellCombination.impossible_combination (by decide) (by decide) _ ha
  · exact AppellCombination.impossible_combination (by decide) (by decide) _ hk

