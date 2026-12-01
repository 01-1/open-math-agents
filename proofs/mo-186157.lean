import OMAStatements.S_mo_186157

/-!
# Proof of mo-186157

We take `P = AntichainNat` (a copy of `ℕ`) endowed with the discrete (antichain) partial order
`x ≤ y ↔ x = y`.
* `orderDim P ≤ 2`, witnessed by the usual order on `ℕ` and its reverse.
* `intervalTopology P` is the cofinite topology: every cofinite subset is open, and every
  nonempty open subset is cofinite.
* For every `n : ℕ`, the open cover `U i = {k | n + 2 ≤ k.val} ∪ {⟨i⟩}` (`i : Fin (n + 2)`) admits
  no finite open refinement of order at most `n`: any refinement selects `n + 2` distinct nonempty
  (hence cofinite) open sets covering `0, 1, ..., n + 1`, whose intersection is nonempty.
* Hence `coveringDim (intervalTopology P) = ⊤`, whose coercion to `Cardinal` is `ℵ₀ > 2 ≥ orderDim P`.
-/

namespace Mo186157Proof

open Topology OMA.S_mo_186157

private structure AntichainNat where
  val : ℕ

private instance : PartialOrder AntichainNat where
  le := (· = ·)
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun h => h.2 h.1.symm⟩
  le_antisymm _ _ h _ := h

private lemma antichainNat_infinite : (Set.univ : Set AntichainNat).Infinite := by
  have hinj : Function.Injective AntichainNat.mk := fun _ _ h => congrArg AntichainNat.val h
  exact Set.infinite_univ.image (fun _ _ _ _ h => hinj h) |>.mono (Set.subset_univ _)

private lemma orderDim_antichain_le_two :
    orderDim AntichainNat ≤ 2 := by
  let r₁ : AntichainNat → AntichainNat → Prop := fun x y => x.val ≤ y.val
  let r₂ : AntichainNat → AntichainNat → Prop := fun x y => y.val ≤ x.val
  let L : Set (AntichainNat → AntichainNat → Prop) := {r₁, r₂}
  have hmem : Cardinal.mk L ∈
      {κ | ∃ L : Set (AntichainNat → AntichainNat → Prop),
        (∀ r ∈ L, (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
          (∀ x y, r x y → r y x → x = y) ∧ (∀ x y, r x y ∨ r y x)) ∧
        (∀ x y : AntichainNat, x ≤ y ↔ ∀ r ∈ L, r x y) ∧ Cardinal.mk L = κ} := by
    refine ⟨L, ?_, ?_, rfl⟩
    · intro r hr
      rcases hr with rfl | rfl
      · exact ⟨fun x => Nat.le_refl x.val, fun _ _ _ => Nat.le_trans,
          fun x y h1 h2 => by cases x; cases y; exact congrArg AntichainNat.mk (Nat.le_antisymm h1 h2),
          fun x y => Nat.le_total x.val y.val⟩
      · exact ⟨fun x => Nat.le_refl x.val, fun _ _ _ h1 h2 => Nat.le_trans h2 h1,
          fun x y h1 h2 => by cases x; cases y; exact congrArg AntichainNat.mk (Nat.le_antisymm h2 h1),
          fun x y => (Nat.le_total x.val y.val).symm⟩
    · intro x y
      constructor
      · intro hxy r hr
        have heq : x = y := hxy
        subst heq
        rcases hr with rfl | rfl <;> exact Nat.le_refl x.val
      · intro hall
        have h1 : x.val ≤ y.val := hall r₁ (by simp [L])
        have h2 : y.val ≤ x.val := hall r₂ (by simp [L])
        cases x
        cases y
        exact congrArg AntichainNat.mk (Nat.le_antisymm h1 h2)
  have hle : orderDim AntichainNat ≤ Cardinal.mk L :=
    csInf_le (OrderBot.bddBelow _) hmem
  have hcard : Cardinal.mk L ≤ 2 := by
    let g : Fin 2 → L := fun i =>
      if i.1 = 0 then ⟨r₁, by simp [L]⟩ else ⟨r₂, by simp [L]⟩
    have hsurj : Function.Surjective g := by
      rintro ⟨r, hr⟩
      rcases hr with rfl | rfl
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
    have h1 : Cardinal.mk L ≤ Cardinal.mk (Fin 2) := Cardinal.mk_le_of_surjective hsurj
    simpa using h1
  exact hle.trans hcard

private lemma compl_singleton_open (x : AntichainNat) :
    IsOpen[intervalTopology AntichainNat] ({x}ᶜ : Set AntichainNat) := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  left
  refine ⟨x, ?_⟩
  ext y
  change y ≠ x ↔ ¬ (y = x)
  rfl

private lemma isOpen_of_cofinite {s : Set AntichainNat} (hs : sᶜ.Finite) :
    IsOpen[intervalTopology AntichainNat] s := by
  let _ : TopologicalSpace AntichainNat := intervalTopology AntichainNat
  have hseq : s = ⋂ x ∈ sᶜ, ({x}ᶜ : Set AntichainNat) := by
    ext y
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hy x hx hEq
      exact hx (hEq ▸ hy)
    · intro h
      by_contra hny
      exact h y hny rfl
  rw [hseq]
  exact hs.isOpen_biInter fun x _ => compl_singleton_open x

private lemma cofinite_of_isOpen_nonempty {s : Set AntichainNat}
    (hs : IsOpen[intervalTopology AntichainNat] s) (hne : s.Nonempty) : sᶜ.Finite := by
  induction hs with
  | basic u hu =>
    rcases hu with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have : Set.Iic x = ({x} : Set AntichainNat) := by
        ext y; change y = x ↔ y = x; rfl
      rw [this, compl_compl]
      exact Set.finite_singleton x
    · have : Set.Ici x = ({x} : Set AntichainNat) := by
        ext y; change x = y ↔ y = x; exact eq_comm
      rw [this, compl_compl]
      exact Set.finite_singleton x
  | univ =>
    simp
  | inter u v _ _ ihu ihv =>
    rcases hne with ⟨x, hxu, hxv⟩
    rw [Set.compl_inter]
    exact (ihu ⟨x, hxu⟩).union (ihv ⟨x, hxv⟩)
  | sUnion S _ ih =>
    rcases hne with ⟨x, u, huS, hxu⟩
    have hufin : uᶜ.Finite := ih u huS ⟨x, hxu⟩
    exact hufin.subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem huS))

private lemma not_coveringDimLE (n : ℕ) :
    ¬ CoveringDimLE (intervalTopology AntichainNat) n := by
  intro hcov
  let t := intervalTopology AntichainNat
  let F : Set AntichainNat := {k | k.val < n + 2}
  let U : Fin (n + 2) → Set AntichainNat := fun i => Fᶜ ∪ {AntichainNat.mk i.val}
  have hFfin : F.Finite := by
    have hsub : F = AntichainNat.mk '' {k : ℕ | k < n + 2} := by
      ext ⟨m⟩
      simp [F]
    rw [hsub]
    exact (Set.finite_lt_nat (n + 2)).image AntichainNat.mk
  have hUopen : ∀ i, IsOpen[t] (U i) := by
    intro i
    apply isOpen_of_cofinite
    exact hFfin.subset (by intro x hx; simp [U] at hx; exact hx.2)
  have hUcover : (⋃ i, U i) = Set.univ := by
    ext ⟨m⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hm : m < n + 2
    · exact ⟨⟨m, hm⟩, Or.inr rfl⟩
    · exact ⟨⟨0, Nat.succ_pos _⟩, Or.inl hm⟩
  rcases hcov (Fin (n + 2)) U hUopen hUcover with
    ⟨κ, hfinκ, V, hVopen, hVcover, hVref, hVord⟩
  have hchoose : ∀ i : Fin (n + 2), ∃ j : κ, AntichainNat.mk i.val ∈ V j := by
    intro i
    have hmem : AntichainNat.mk i.val ∈ ⋃ j, V j := by rw [hVcover]; trivial
    exact Set.mem_iUnion.mp hmem
  choose j hj using hchoose
  have hj_inj : Function.Injective j := by
    intro i₁ i₂ hji
    rcases hVref (j i₁) with ⟨i₀, hsub⟩
    have h1 : AntichainNat.mk i₁.val ∈ U i₀ := hsub (hj i₁)
    have h2 : AntichainNat.mk i₂.val ∈ U i₀ := hsub (hji ▸ hj i₂)
    have h1' : i₁.val = i₀.val := by
      rcases h1 with hF | heq
      · exact False.elim (hF i₁.isLt)
      · exact congrArg AntichainNat.val heq
    have h2' : i₂.val = i₀.val := by
      rcases h2 with hF | heq
      · exact False.elim (hF i₂.isLt)
      · exact congrArg AntichainNat.val heq
    exact Fin.ext (h1'.trans h2'.symm)
  have hbad_fin : (⋃ i : Fin (n + 2), (V (j i))ᶜ).Finite :=
    Set.finite_iUnion fun i =>
      cofinite_of_isOpen_nonempty (hVopen (j i)) ⟨AntichainNat.mk i.val, hj i⟩
  have hnot_univ : (⋃ i : Fin (n + 2), (V (j i))ᶜ) ≠ Set.univ := by
    intro heq
    exact antichainNat_infinite (heq ▸ hbad_fin)
  obtain ⟨x, hx_not⟩ : ∃ x : AntichainNat, x ∉ ⋃ i : Fin (n + 2), (V (j i))ᶜ := by
    by_contra hall
    push Not at hall
    apply hnot_univ
    ext x
    simp [hall x]
  have hxV : ∀ i : Fin (n + 2), x ∈ V (j i) := by
    intro i
    by_contra hnot
    exact hx_not (Set.mem_iUnion.mpr ⟨i, hnot⟩)
  let f : Fin (n + 2) → {k : κ // x ∈ V k} := fun i => ⟨j i, hxV i⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h =>
    hj_inj (congrArg Subtype.val h)
  have hcard_le : Nat.card (Fin (n + 2)) ≤ Nat.card {k : κ // x ∈ V k} :=
    Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_fin] at hcard_le
  have hord := hVord x
  omega

private lemma coveringDim_antichain :
    coveringDim (intervalTopology AntichainNat) = ⊤ := by
  unfold coveringDim
  have hempty :
      {d : ℕ∞ | ∃ n : ℕ, d = n ∧ CoveringDimLE (intervalTopology AntichainNat) n} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨n, _, hcov⟩
    exact not_coveringDimLE n hcov
  rw [hempty, sInf_empty]

end Mo186157Proof

theorem OMA.solution : type_of% @OMA.S_mo_186157.main := by
  refine ⟨Mo186157Proof.AntichainNat, inferInstance, ?_⟩
  rw [Mo186157Proof.coveringDim_antichain]
  have hle : OMA.S_mo_186157.orderDim Mo186157Proof.AntichainNat ≤ 2 :=
    Mo186157Proof.orderDim_antichain_le_two
  have htop : (((⊤ : ℕ∞) : Cardinal)) = Cardinal.aleph0 := by
    simp
  rw [htop]
  exact lt_of_le_of_lt hle (by exact_mod_cast (Cardinal.natCast_lt_aleph0 (n := 2)))
