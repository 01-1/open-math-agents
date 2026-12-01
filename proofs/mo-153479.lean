import OMAStatements.S_mo_153479
import Mathlib

namespace P153479

abbrev B := ℕ × ℝ → ZMod 2
abbrev A := Bᵐᵒᵖ

def ev (q : ℕ × ℝ) : A →+ ZMod 2 :=
  (Pi.evalAddMonoidHom (fun _ => ZMod 2) q).comp MulOpposite.opAddEquiv.symm.toAddMonoidHom

lemma ev_apply (q : ℕ × ℝ) (a : A) : ev q a = (MulOpposite.unop a) q := rfl

lemma ev_mul (q : ℕ × ℝ) (a b : A) : ev q (a * b) = ev q a * ev q b := by
  simp only [ev_apply, MulOpposite.unop_mul, Pi.mul_apply]; ring

def J1 : Submodule A A where
  carrier := {a | ∃ N : ℕ, ∀ q, ev q a ≠ 0 → q.1 < N}
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun q hq => ?_⟩
    rw [map_add] at hq
    by_cases h : ev q a = 0
    · rw [h, zero_add] at hq; exact lt_of_lt_of_le (hM q hq) (le_max_right _ _)
    · exact lt_of_lt_of_le (hN q h) (le_max_left _ _)
  zero_mem' := ⟨0, fun q hq => by simp at hq⟩
  smul_mem' := by
    rintro c a ⟨N, hN⟩
    refine ⟨N, fun q hq => hN q ?_⟩
    rw [smul_eq_mul, ev_mul] at hq
    intro h; rw [h, mul_zero] at hq; exact hq rfl

def J2 : Submodule A A where
  carrier := {a | ∃ T : Finset ℝ, ∀ q, ev q a ≠ 0 → q.2 ∈ T}
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N ∪ M, fun q hq => ?_⟩
    rw [map_add] at hq
    by_cases h : ev q a = 0
    · rw [h, zero_add] at hq; exact Finset.mem_union_right _ (hM q hq)
    · exact Finset.mem_union_left _ (hN q h)
  zero_mem' := ⟨∅, fun q hq => by simp at hq⟩
  smul_mem' := by
    rintro c a ⟨N, hN⟩
    refine ⟨N, fun q hq => hN q ?_⟩
    rw [smul_eq_mul, ev_mul] at hq
    intro h; rw [h, mul_zero] at hq; exact hq rfl

lemma memJ {a : A} (h : a ∈ J1 ⊔ J2) : ∃ (N : ℕ) (T : Finset ℝ), ∀ q, ev q a ≠ 0 → q.1 < N ∨ q.2 ∈ T := by
  obtain ⟨y, ⟨N, hN⟩, z, ⟨T, hT⟩, rfl⟩ := Submodule.mem_sup.1 h
  refine ⟨N, T, fun q hq => ?_⟩
  rw [map_add] at hq
  by_cases h : ev q y = 0
  · rw [h, zero_add] at hq; exact Or.inr (hT q hq)
  · exact Or.inl (hN q h)

def ρ (N : ℕ) : A := MulOpposite.op (fun q => if q.1 = N then 1 else 0)
noncomputable def κ (c : ℝ) : A := MulOpposite.op (fun q => if q.2 = c then 1 else 0)

lemma ρ_mem (N : ℕ) : ρ N ∈ J1 ⊔ J2 :=
  Submodule.mem_sup_left ⟨N + 1, fun q hq => by
    simp only [ev_apply, ρ, MulOpposite.unop_op] at hq
    split_ifs at hq with h
    · omega
    · exact absurd rfl hq⟩

lemma κ_mem (c : ℝ) : κ c ∈ J1 ⊔ J2 :=
  Submodule.mem_sup_right ⟨{c}, fun q hq => by
    simp only [ev_apply, κ, MulOpposite.unop_op] at hq
    split_ifs at hq with h
    · simp [h]
    · exact absurd rfl hq⟩

lemma core : ¬ Module.Projective A ↥(J1 ⊔ J2) := by
  intro hP
  obtain ⟨s, hs⟩ := hP.out
  choose Np Tp hNT using fun p : ↥(J1 ⊔ J2) => memJ p.2
  let rho : ℕ → ↥(J1 ⊔ J2) := fun N => ⟨ρ N, ρ_mem N⟩
  let kap : ℝ → ↥(J1 ⊔ J2) := fun c => ⟨κ c, κ_mem c⟩
  have hexp : ∀ (x : ↥(J1 ⊔ J2)) q, ev q (x : A) =
      ∑ p ∈ (s x).support, ev q (s x p) * ev q (p : A) := by
    intro x q
    have h := congrArg (fun y : ↥(J1 ⊔ J2) => ev q (y : A)) (hs x)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul, id, map_sum, smul_eq_mul, ev_mul] at h
    exact h.symm
  have hlin : ∀ N c p, ev (N, c) (s (kap c) p) = ev (N, c) (s (rho N) p) := by
    intro N c p
    have e : (ρ N) • kap c = (κ c) • rho N := by
      apply Subtype.ext
      simp only [Submodule.coe_smul, smul_eq_mul, rho, kap]
      exact mul_comm _ _
    have h := congrArg (fun f => f p) (congrArg s e)
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    have h2 := congrArg (ev (N, c)) h
    simp only [ev_mul] at h2
    have h3 : ev (N, c) (ρ N) = 1 := by simp [ev_apply, ρ]
    have h4 : ev (N, c) (κ c) = 1 := by simp [ev_apply, κ]
    rw [h3, h4, one_mul, one_mul] at h2
    exact h2
  let Nc : ℝ → ℕ := fun c => (s (kap c)).support.sup Np
  have key : ∀ (N : ℕ) (c : ℝ), Nc c ≤ N → ∃ p ∈ (s (rho N)).support, c ∈ Tp p := by
    intro N c hc
    have h1 := hexp (kap c) (N, c)
    have h4 : ev (N, c) (κ c) = 1 := by simp [ev_apply, κ]
    have h5 : ev (N, c) ((kap c : ↥(J1 ⊔ J2)) : A) = 1 := h4
    rw [h5] at h1
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    have hpa : ev (N, c) (p : A) ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have hsa : ev (N, c) (s (kap c) p) ≠ 0 := fun h => hne (by rw [h, zero_mul])
    rcases hNT p (N, c) hpa with h | h
    · exfalso
      have : Np p ≤ Nc c := Finset.le_sup hp
      simp only at h; omega
    · refine ⟨p, ?_, h⟩
      rw [Finsupp.mem_support_iff]
      intro h0
      exact hsa (by rw [hlin, h0, map_zero])
  have hfin : ∀ N : ℕ, {c : ℝ | Nc c ≤ N}.Finite := by
    intro N
    apply Set.Finite.subset ((s (rho N)).support.finite_toSet.biUnion fun p _ => (Tp p).finite_toSet)
    intro c hc
    obtain ⟨p, hp, hcp⟩ := key N c hc
    exact Set.mem_biUnion hp hcp
  have hcount : (Set.univ : Set ℝ).Countable := by
    have : (Set.univ : Set ℝ) = ⋃ N : ℕ, {c : ℝ | Nc c ≤ N} := by
      ext c; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact ⟨Nc c, le_rfl⟩
    rw [this]
    exact Set.countable_iUnion fun N => (hfin N).countable
  exact Cardinal.not_countable_real hcount

lemma A_ext {a b : A} (h : ∀ q, ev q a = ev q b) : a = b := by
  apply MulOpposite.unop_injective
  funext q; exact h q

lemma ofSF_apply {ι : Type} (f : ι → A) (hf : (Function.support f).Finite) (i : ι) :
    (Finsupp.ofSupportFinite f hf) i = f i := rfl

lemma proj_of (J : Submodule A A) {ι : Type} (e : ι → A) (hmem : ∀ i, e i ∈ J)
    (hdisj : ∀ i j q, ev q (e i) = 1 → ev q (e j) = 1 → i = j)
    (hcov : ∀ q, ∃ i, ev q (e i) = 1)
    (h01 : ∀ i q, ev q (e i) ≠ 1 → ev q (e i) = 0)
    (hfin : ∀ x ∈ J, Set.Finite {i | x * e i ≠ 0}) : Module.Projective A J := by
  classical
  let e' : ι → J := fun i => ⟨e i, hmem i⟩
  let L : J →ₗ[A] (ι →₀ A) :=
    { toFun := fun x => Finsupp.ofSupportFinite (fun i => (x : A) * e i) (hfin x x.2)
      map_add' := by
        intro x y; ext i
        exact add_mul (x : A) (y : A) (e i)
      map_smul' := by
        intro c x; ext i
        exact mul_assoc c (x : A) (e i) }
  refine ⟨⟨(Finsupp.lmapDomain A A e').comp L, fun x => ?_⟩⟩
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  rw [Finsupp.linearCombination_mapDomain]
  apply Subtype.ext
  apply A_ext
  intro q
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, map_sum]
  obtain ⟨i0, hi0⟩ := hcov q
  have hterm : ∀ i, ev q (((L x) i • e' i : J) : A) = if i = i0 then ev q (x : A) else 0 := by
    intro i
    show ev q ((x : A) * e i * e i) = _
    rw [ev_mul, ev_mul]
    split_ifs with h
    · subst h; rw [hi0]; ring
    · have : ev q (e i) = 0 := h01 i q (fun h1 => h (hdisj i i0 q h1 hi0))
      rw [this]; ring
  refine (Finset.sum_congr rfl (fun i _ => hterm i)).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff] at h
    have h2 : ev q ((x : A) * e i0) = 0 := by
      rw [show (x : A) * e i0 = (L x) i0 from rfl, h, map_zero]
    rw [ev_mul, hi0, mul_one] at h2
    exact h2.symm

lemma ev_ρ (N : ℕ) (q : ℕ × ℝ) : ev q (ρ N) = if q.1 = N then 1 else 0 := rfl
lemma ev_κ (c : ℝ) (q : ℕ × ℝ) : ev q (κ c) = if q.2 = c then 1 else 0 := rfl

lemma J1_proj : Module.Projective A J1 := by
  apply proj_of J1 ρ
  · intro N
    exact ⟨N + 1, fun q hq => by
      rw [ev_ρ] at hq
      split_ifs at hq with h
      · omega
      · exact absurd rfl hq⟩
  · intro i j q hi hj
    rw [ev_ρ] at hi hj
    split_ifs at hi hj with h1 h2 <;> simp_all
  · intro q; exact ⟨q.1, by simp [ev_ρ]⟩
  · intro i q h
    rw [ev_ρ] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  · rintro x ⟨N, hN⟩
    apply (Set.finite_lt_nat N).subset
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi ⊢
    by_contra hcon
    apply hi
    apply A_ext; intro q
    rw [ev_mul, ev_ρ, map_zero]
    split_ifs with h
    · by_contra h2
      rw [mul_one] at h2
      have := hN q h2; omega
    · ring

lemma J2_proj : Module.Projective A J2 := by
  apply proj_of J2 κ
  · intro c
    exact ⟨{c}, fun q hq => by
      rw [ev_κ] at hq
      split_ifs at hq with h
      · simp [h]
      · exact absurd rfl hq⟩
  · intro i j q hi hj
    rw [ev_κ] at hi hj
    split_ifs at hi hj with h1 h2 <;> simp_all
  · intro q; exact ⟨q.2, by simp [ev_κ]⟩
  · intro i q h
    rw [ev_κ] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  · rintro x ⟨T, hT⟩
    apply T.finite_toSet.subset
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    by_contra hcon
    apply hi
    apply A_ext; intro q
    rw [ev_mul, ev_κ, map_zero]
    split_ifs with h
    · by_contra h2
      rw [mul_one] at h2
      have := hT q h2; rw [h] at this; exact hcon this
    · ring

lemma idem (a : A) : a * a = a := by
  apply A_ext; intro q
  rw [ev_mul]
  generalize ev q a = z
  fin_cases z <;> rfl

lemma semihered : OMA.S_mo_153479.RightSemihereditary B := by
  classical
  intro I hI
  obtain ⟨G, hG⟩ := hI
  set e : A := 1 - ∏ g ∈ G, (1 - g) with he_def
  have hpart : ∀ s : Finset A, s ⊆ G → 1 - ∏ g ∈ s, (1 - g) ∈ Submodule.span A (G : Set A) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have h1 := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
      have h2 : a ∈ Submodule.span A (G : Set A) :=
        Submodule.subset_span (hs (Finset.mem_insert_self a s))
      have : 1 - (1 - a) * ∏ g ∈ s, (1 - g) = (1 - ∏ g ∈ s, (1 - g)) + (∏ g ∈ s, (1 - g)) • a := by
        rw [smul_eq_mul]; ring
      rw [this]
      exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2)
  have heI : e ∈ I := hG ▸ hpart G le_rfl
  have hge : ∀ g ∈ G, g * e = g := by
    intro g hg
    rw [he_def, mul_sub, mul_one, ← Finset.mul_prod_erase G (fun g => 1 - g) hg, ← mul_assoc,
      mul_sub, mul_one, idem, sub_self, zero_mul, sub_zero]
  have hxe : ∀ x ∈ I, x * e = x := by
    intro x hx
    rw [← hG] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hge x hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, hx, hy]
    | smul a x _ hx => rw [smul_eq_mul, mul_assoc, hx]
  let sI : A →ₗ[A] I :=
    { toFun := fun a => ⟨a * e, by rw [← smul_eq_mul]; exact I.smul_mem a heI⟩
      map_add' := fun a b => Subtype.ext (add_mul a b e)
      map_smul' := fun c a => Subtype.ext (mul_assoc c a e) }
  exact Module.Projective.of_split I.subtype sI (LinearMap.ext fun x => Subtype.ext (hxe x x.2))

end P153479

open P153479 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153479.main) := by
  intro h
  let F : Submodule A (A × A) := Submodule.span A {((1 : A), (1 : A))}
  let S : Submodule A (A × A) := J1.prod J2
  have hJ1 := J1_proj
  have hJ2 := J2_proj
  have hS : Module.Projective A S := by
    let i : S →ₗ[A] J1 × J2 :=
      LinearMap.prod
        (LinearMap.codRestrict J1 ((LinearMap.fst A A A).comp S.subtype) (fun x => x.2.1))
        (LinearMap.codRestrict J2 ((LinearMap.snd A A A).comp S.subtype) (fun x => x.2.2))
    let s : J1 × J2 →ₗ[A] S :=
      LinearMap.codRestrict S (LinearMap.prodMap J1.subtype J2.subtype)
        (fun x => ⟨x.1.2, x.2.2⟩)
    exact Module.Projective.of_split i s (LinearMap.ext fun x => rfl)
  have hFS := h B semihered (A × A) F S (Submodule.fg_span_singleton _) hS
  have hmem : ∀ x : A × A, x ∈ F ⊔ S → x.1 - x.2 ∈ J1 ⊔ J2 := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have : (r • ((1 : A), (1 : A)) + z).1 - (r • ((1 : A), (1 : A)) + z).2 = z.1 - z.2 := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]; ring
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hz.1) (Submodule.mem_sup_right hz.2)
  have hmem2 : ∀ j : A, j ∈ J1 ⊔ J2 → ((j, 0) : A × A) ∈ F ⊔ S := by
    intro j hj
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hj
    have h2 : (2 : A) = 0 := by
      apply A_ext; intro q
      rw [map_zero]
      show (2 : ZMod 2) = 0
      rfl
    have e : ((y + z, 0) : A × A) = (-z) • ((1 : A), (1 : A)) + (y, z) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
        linear_combination z * h2
      · simp
    rw [e]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (show ((y, z) : A × A) ∈ S from ⟨hy, hz⟩)
  let s' : ↥(F ⊔ S) →ₗ[A] ↥(J1 ⊔ J2) :=
    LinearMap.codRestrict (J1 ⊔ J2)
      ((LinearMap.fst A A A - LinearMap.snd A A A).comp (F ⊔ S).subtype)
      (fun x => hmem x.1 x.2)
  let i' : ↥(J1 ⊔ J2) →ₗ[A] ↥(F ⊔ S) :=
    LinearMap.codRestrict (F ⊔ S) ((LinearMap.inl A A A).comp (J1 ⊔ J2).subtype)
      (fun x => hmem2 x.1 x.2)
  have := Module.Projective.of_split i' s'
    (LinearMap.ext fun x => Subtype.ext (by show (x : A) - 0 = (x : A); exact sub_zero _))
  exact core this
