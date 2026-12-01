import OMAStatements.S_arxiv_2204_08930

open scoped BigOperators
open OMA.S_arxiv_2204_08930

namespace DaisyCounterexample

private abbrev BinaryVector (r : ℕ) := Fin r → ZMod 2

private noncomputable def basesOn {n r : ℕ} (v : Fin n → BinaryVector r) :
    Finset (Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard r).filter
    (fun s => LinearIndepOn (ZMod 2) v (s : Set (Fin n)))

private theorem mem_basesOn {n r : ℕ} {v : Fin n → BinaryVector r} {s : Finset (Fin n)} :
    s ∈ basesOn v ↔ s.card = r ∧ LinearIndepOn (ZMod 2) v (s : Set (Fin n)) := by
  classical
  simp [basesOn, Finset.mem_powersetCard]

/-- In the quotient by the span of the core, the petals would give four distinct
nonzero vectors in a two-dimensional binary space. -/
private theorem basesOn_daisyFree {n r : ℕ} (v : Fin n → BinaryVector r) :
    ¬ HasDaisy 2 r (basesOn v) := by
  classical
  rintro ⟨s, u, hs, hu, hd⟩
  have pair_indep (i j : Fin 4) (hij : i ≠ j) :
      LinearIndepOn (ZMod 2) v (insert (u i) (insert (u j) (s : Set (Fin n)))) := by
    have hp : ({i, j} : Finset (Fin 4)).card = 2 := by simp [hij]
    have h := (mem_basesOn.mp (hd {i, j} hp)).2
    simpa [Finset.map_insert, Set.union_insert] using h
  have hcore : LinearIndepOn (ZMod 2) v (s : Set (Fin n)) :=
    (pair_indep 0 1 (by decide)).mono fun x hx => Or.inr (Or.inr hx)
  let W := Submodule.span (ZMod 2) (v '' (s : Set (Fin n)))
  have hW : Module.finrank (ZMod 2) W = s.card := by
    have h := finrank_span_eq_card hcore
    change Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range ((s : Set (Fin n)).domRestrict v))) = _ at h
    rw [Set.range_domRestrict, Fintype.card_eq_nat_card] at h
    exact h.trans (Nat.card_eq_finsetCard s)
  have hdim : Module.finrank (ZMod 2) (BinaryVector r ⧸ W) = 2 := by
    have h := W.finrank_quotient_add_finrank
    rw [hW, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  let q (i : Fin 4) : BinaryVector r ⧸ W := Submodule.Quotient.mk (v (u i))
  let U (j : Fin 4) := Submodule.span (ZMod 2) (v '' insert (u j) (s : Set (Fin n)))
  have hle (j : Fin 4) : W ≤ U j :=
    Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
  have houtside (i j : Fin 4) (hij : i ≠ j) : v (u i) ∉ U j := by
    apply (pair_indep i j hij).notMem_span_of_insert
    exact fun h => h.elim (fun h => hij (u.injective h)) (hu i)
  have hq_ne (i : Fin 4) : q i ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact fun h => houtside i j hj.symm (hle j ((Submodule.Quotient.mk_eq_zero W).mp h))
  have hq_inj : Function.Injective q := by
    intro i j h
    by_contra hij
    have hsub : v (u i) - v (u j) ∈ W := (Submodule.Quotient.eq W).mp h
    have hj : v (u j) ∈ U j := Submodule.subset_span ⟨u j, Set.mem_insert _ _, rfl⟩
    exact houtside i j hij (sub_add_cancel (v (u i)) (v (u j)) ▸ (U j).add_mem (hle j hsub) hj)
  let _ : Fintype (BinaryVector r ⧸ W) := Fintype.ofFinite _
  have hcard : Fintype.card (BinaryVector r ⧸ W) = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hdim, ZMod.card]
    decide
  have hnonzero : Fintype.card {x : BinaryVector r ⧸ W // x ≠ 0} = 3 := by
    rw [Fintype.card_subtype_compl (fun x : BinaryVector r ⧸ W => x = 0),
      Fintype.card_subtype_eq, hcard]
  have h := Fintype.card_le_of_injective (fun i => (⟨q i, hq_ne i⟩ :
    {x : BinaryVector r ⧸ W // x ≠ 0})) (fun _ _ h => hq_inj (congrArg Subtype.val h))
  rw [Fintype.card_fin, hnonzero] at h
  omega

private theorem halfPowProduct (k : ℕ) :
    (1 / 2 : ℝ) + (1 / 2) ^ (k + 1) ≤
      ∏ i ∈ Finset.range k, (1 - (1 / 2 : ℝ) ^ (i + 2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          (by omega : 1 ≤ k + 1)
    have ha : 0 ≤ (1 : ℝ) - (1 / 2) ^ (k + 2) :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have hmul := mul_le_mul_of_nonneg_right ih ha
    have haux := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 2))
      (show 0 ≤ 1 - ((1 / 2 : ℝ) + (1 / 2) ^ (k + 1)) from by linarith)
    have hstep : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2) ^ (k + 1) / 2 := by
      rw [pow_succ]
      ring
    change (1 / 2 : ℝ) + (1 / 2) ^ (k + 2) ≤ _
    linarith only [hmul, haux, hstep]

private theorem halfPowProduct_lb (r : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ i ∈ Finset.range r, (1 - (1 / 2 : ℝ) ^ (i + 1)) := by
  cases r with
  | zero => norm_num
  | succ k =>
    rw [Finset.prod_range_succ']
    simp only [zero_add, pow_one]
    have h := halfPowProduct k
    have hn := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)
    linarith

/-- At least a quarter of the ordered tuples of length $r$ in $\mathbb{F}_2^r$ are bases. -/
private theorem independentTuples_lb (r : ℕ) :
    Nat.card (Fin r → BinaryVector r) ≤
      4 * Nat.card {v : Fin r → BinaryVector r // LinearIndependent (ZMod 2) v} := by
  have hr : r ≤ Module.finrank (ZMod 2) (BinaryVector r) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hcard : Nat.card {v : Fin r → BinaryVector r // LinearIndependent (ZMod 2) v} =
      ∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => 2 ^ r - 2 ^ i)]
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ZMod.card] using
      card_linearIndependent (K := ZMod 2) hr
  rw [hcard]
  simp only [BinaryVector, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hnormalized :
      (∏ i ∈ Finset.range r, ((2 ^ r - 2 ^ i : ℕ) : ℝ)) =
        ((2 : ℝ) ^ r) ^ r * ∏ i ∈ Finset.range r, (1 - (1 / 2 : ℝ) ^ (i + 1)) := by
    calc
      _ = ∏ i ∈ Finset.range r, ((2 : ℝ) ^ r * (1 - (1 / 2 : ℝ) ^ (r - i))) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hir := (Finset.mem_range.mp hi).le
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide : 0 < 2) hir)]
        push_cast
        have hprod : (2 : ℝ) ^ r * (1 / 2) ^ (r - i) = (2 : ℝ) ^ i := calc
          _ = (2 : ℝ) ^ i * ((2 : ℝ) ^ (r - i) * (1 / 2 : ℝ) ^ (r - i)) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hir]
          _ = _ := by
            rw [← mul_pow]
            norm_num
        rw [mul_sub, mul_one, hprod]
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          ← Finset.prod_range_reflect (fun i => 1 - (1 / 2 : ℝ) ^ (i + 1)) r]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        have hir := Finset.mem_range.mp hi
        have he : r - i = r - 1 - i + 1 := by omega
        simp only [he]
  have hreal : ((2 : ℝ) ^ r) ^ r ≤ 4 * ((∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i) : ℕ) : ℝ) := by
    rw [Nat.cast_prod, hnormalized]
    have h := mul_le_mul_of_nonneg_left (halfPowProduct_lb r)
      (show 0 ≤ ((2 : ℝ) ^ r) ^ r by positivity)
    linarith only [h]
  exact_mod_cast hreal

private theorem card_labellings_split {α β : Type} (p : α → Prop) [DecidablePred p]
    (P : ({x : α // p x} → β) → Prop) :
    Nat.card {v : α → β // P (fun i => v i)} =
      Nat.card {v : {x : α // p x} → β // P v} * Nat.card ({x : α // ¬p x} → β) := by
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => β)
  let e' := (e.subtypeEquiv (p := fun v => P (fun i => v i)) (q := fun w => P w.1)
    (fun _ => Iff.rfl)).trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := P))
  exact (Nat.card_congr e').trans (Nat.card_prod _ _)

private theorem card_independentFunctions_congr (r : ℕ) {α β : Type} (e : α ≃ β) :
    Nat.card {v : α → BinaryVector r // LinearIndependent (ZMod 2) v} =
      Nat.card {v : β → BinaryVector r // LinearIndependent (ZMod 2) v} := by
  let e' := e.arrowCongr (Equiv.refl (BinaryVector r))
  have h (v : α → BinaryVector r) :
      LinearIndependent (ZMod 2) v ↔ LinearIndependent (ZMod 2) (e' v) :=
    (linearIndependent_equiv (R := ZMod 2) e.symm (f := v)).symm
  exact Nat.card_congr (e'.subtypeEquiv h)

/-- Every independent labelling of the prescribed set has the same number of
extensions, given by arbitrary labellings of its complement. -/
private theorem goodLabellings_lb {n r : ℕ} (s : Finset (Fin n)) (hs : s.card = r) :
    Nat.card (Fin n → BinaryVector r) ≤
      4 * Nat.card {v : Fin n → BinaryVector r // s ∈ basesOn v} := by
  classical
  let e : s ≃ Fin r := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)
  let Outside := {i : Fin n // i ∉ s} → BinaryVector r
  have hall : Nat.card (Fin n → BinaryVector r) =
      Nat.card (s → BinaryVector r) * Nat.card Outside :=
    (Nat.card_congr (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => BinaryVector r))).trans
      (Nat.card_prod _ _)
  have hinside : Nat.card (s → BinaryVector r) = Nat.card (Fin r → BinaryVector r) :=
    Nat.card_congr (e.arrowCongr (Equiv.refl _))
  have hgood : Nat.card {v : Fin n → BinaryVector r // s ∈ basesOn v} =
      Nat.card {w : s → BinaryVector r // LinearIndependent (ZMod 2) w} * Nat.card Outside :=
    calc
      _ = Nat.card {v : Fin n → BinaryVector r //
          LinearIndependent (ZMod 2) (fun x : s => v x)} :=
        Nat.card_congr (Equiv.subtypeEquivRight (fun _ => mem_basesOn.trans (and_iff_right hs)))
      _ = _ := card_labellings_split (β := BinaryVector r) (· ∈ s)
        (fun w : s → BinaryVector r => LinearIndependent (ZMod 2) w)
  rw [hall, hinside, hgood, card_independentFunctions_congr r e, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (independentTuples_lb r)

private theorem basesOn_card_le_extremal {n r : ℕ} (v : Fin n → BinaryVector r) :
    (basesOn v).card ≤ extremal 2 r n := by
  classical
  unfold extremal
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ h => (mem_basesOn.mp h).1, basesOn_daisyFree v⟩

/-- Counting incidences between labellings and their bases gives a family of
density at least one quarter on every ground set. -/
private theorem choose_le_four_mul_extremal (n r : ℕ) :
    n.choose r ≤ 4 * extremal 2 r n := by
  classical
  let sets := (Finset.univ : Finset (Fin n)).powersetCard r
  let labels : Finset (Fin n → BinaryVector r) := Finset.univ
  have hsum : (∑ _s ∈ sets, labels.card) ≤ ∑ _v ∈ labels, 4 * extremal 2 r n := calc
    _ ≤ ∑ s ∈ sets, 4 * ∑ v ∈ labels, if s ∈ basesOn v then 1 else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      simp only [Finset.sum_boole, Nat.cast_id]
      simpa only [labels, Nat.card_eq_fintype_card, Finset.card_univ, Fintype.card_subtype] using
        goodLabellings_lb s (Finset.mem_powersetCard.mp hs).2
    _ = ∑ v ∈ labels, 4 * ∑ s ∈ sets, if s ∈ basesOn v then 1 else 0 := by
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      simp only [Finset.sum_boole, Nat.cast_id]
      have hfilter : sets.filter (· ∈ basesOn v) = basesOn v := by
        ext s
        simp only [sets, Finset.mem_filter, mem_basesOn, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, ← and_assoc, and_self]
      rw [hfilter]
      exact Nat.mul_le_mul_left 4 (basesOn_card_le_extremal v)
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
  rw [mul_comm sets.card labels.card] at hsum
  have hpos : 0 < labels.card := Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
  have h := Nat.le_of_mul_le_mul_left hsum hpos
  simpa only [sets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using h

private theorem density_two_lb (r : ℕ) : (1 / 4 : ℝ) ≤ density 2 r := by
  let _ : Nonempty {k : ℕ // r ≤ k} := ⟨⟨r, le_rfl⟩⟩
  unfold density
  apply le_ciInf
  intro n
  have hpos : (0 : ℝ) < (n.val.choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos n.property
  have h : (n.val.choose r : ℝ) ≤ 4 * (extremal 2 r n : ℝ) := by
    exact_mod_cast choose_le_four_mul_extremal n r
  apply (le_div_iff₀ hpos).mpr
  linarith

end DaisyCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2204_08930.main) := by
  intro h
  have hbad : (1 / 4 : ℝ) ≤ 0 :=
    ge_of_tendsto' (h 2 (by decide)) DaisyCounterexample.density_two_lb
  norm_num at hbad
