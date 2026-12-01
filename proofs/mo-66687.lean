import OMAStatements.S_mo_66687
import Mathlib.Order.Interval.Set.Infinite

namespace OMA.S_mo_66687

open Set Function Filter TopologicalSpace
open scoped Topology

private def toClosed (x : OpenInterval) : ClosedInterval :=
  ⟨x, Ioo_subset_Icc_self x.property⟩

private theorem toClosed_injective : Injective toClosed :=
  fun _ _ h => Subtype.ext (congrArg (fun x : ClosedInterval => (x : ℝ)) h)

private theorem endpoint_injective : Injective endpoint := by
  intro a b hab
  have h := congrArg (fun x : ClosedInterval => (x : ℝ)) hab
  cases a <;> cases b <;> first | rfl | norm_num [endpoint] at h

private theorem interior_iff (x : ClosedInterval) :
    (x : ℝ) ∈ Ioo (0 : ℝ) 1 ↔ ∀ b, x ≠ endpoint b := by
  constructor
  · intro hx b h
    cases b <;> subst x <;> norm_num [endpoint] at hx
  · intro hx
    refine ⟨lt_of_le_of_ne x.property.1 ?_, lt_of_le_of_ne x.property.2 ?_⟩
    · exact fun h => hx false (Subtype.ext h.symm)
    · exact fun h => hx true (Subtype.ext h)

private theorem coordinates_inl (d : OrbitData) (i : Bool × ℕ) :
    d.coordinates (Sum.inl i) = d.ray i := by
  simp [OrbitData.coordinates]

private theorem coordinates_inr (d : OrbitData) (x : ((range d.ray)ᶜ : Set ClosedInterval)) :
    d.coordinates (Sum.inr x) = x.val := by
  simp [OrbitData.coordinates]

private theorem advance_injective (d : OrbitData) : Injective d.advance := by
  have h : Injective (fun i : Bool × ℕ => (i.1, i.2 + 1)) := by
    rintro ⟨a, n⟩ ⟨b, m⟩ hab
    injection hab with h1 h2
    exact Prod.ext h1 (by omega)
  exact d.coordinates.injective.comp
    ((Sum.map_injective.mpr ⟨h, d.perm.injective⟩).comp d.coordinates.symm.injective)

private theorem advance_ray (d : OrbitData) (b : Bool) (n : ℕ) :
    d.advance (d.ray (b, n)) = d.ray (b, n + 1) := by
  unfold OrbitData.advance
  rw [← coordinates_inl d (b, n), d.coordinates.symm_apply_apply, Sum.map_inl,
    coordinates_inl]

private theorem advance_rest (d : OrbitData) (x : ((range d.ray)ᶜ : Set ClosedInterval)) :
    d.advance x.val = (d.perm x).val := by
  unfold OrbitData.advance
  rw [← coordinates_inr d x, d.coordinates.symm_apply_apply, Sum.map_inr,
    coordinates_inr]

private theorem advance_range (d : OrbitData) (x : ClosedInterval) :
    x ∈ range d.advance ↔ (x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rw [interior_iff]
  constructor
  · rintro ⟨y, rfl⟩ b hb
    obtain ⟨z, rfl⟩ := d.coordinates.surjective y
    cases z with
    | inl i =>
      rcases i with ⟨a, n⟩
      rw [coordinates_inl, advance_ray, ← d.start b] at hb
      have hn := congrArg Prod.snd (d.ray.injective hb)
      simp at hn
    | inr z =>
      rw [coordinates_inr, advance_rest, ← d.start b] at hb
      exact (d.perm z).property ⟨(b, 0), hb.symm⟩
  · intro hx
    obtain ⟨z, rfl⟩ := d.coordinates.surjective x
    cases z with
    | inl i =>
      rcases i with ⟨b, _ | n⟩
      · exact (hx b ((coordinates_inl d _).trans (d.start b))).elim
      · exact ⟨d.ray (b, n), (advance_ray d b n).trans (coordinates_inl d _).symm⟩
    | inr z =>
      refine ⟨(d.perm.symm z).val, ?_⟩
      rw [advance_rest, d.perm.apply_symm_apply, coordinates_inr]

private noncomputable def advanceEquiv (d : OrbitData) : ClosedInterval ≃ OpenInterval :=
  Equiv.ofBijective
    (fun x => ⟨(d.advance x : ℝ), (advance_range d _).mp ⟨x, rfl⟩⟩) (by
      constructor
      · intro x y h
        exact advance_injective d (Subtype.ext (congrArg (fun z : OpenInterval => (z : ℝ)) h))
      · intro y
        obtain ⟨x, hx⟩ := (advance_range d (toClosed y)).mpr y.property
        exact ⟨x, Subtype.ext (congrArg (fun z : ClosedInterval => (z : ℝ)) hx)⟩)

private theorem advanceEquiv_spec (d : OrbitData) :
    toClosed ∘ advanceEquiv d = d.advance := by
  funext x
  rfl

private theorem equiv_range (e : ClosedInterval ≃ OpenInterval) (x : ClosedInterval) :
    x ∈ range (toClosed ∘ e) ↔ (x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (e y).property
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, by simp [toClosed]⟩

private theorem iterate_endpoints_injective (e : ClosedInterval ≃ OpenInterval) :
    Injective (fun i : Bool × ℕ => (toClosed ∘ e)^[i.2] (endpoint i.1)) := by
  let g := toClosed ∘ e
  have hg : Injective g := toClosed_injective.comp e.injective
  have hs (a : Bool) (x : ClosedInterval) : g x ≠ endpoint a := by
    exact (interior_iff _).mp (e x).property a
  rintro ⟨a, n⟩ ⟨b, m⟩ h
  change g^[n] (endpoint a) = g^[m] (endpoint b) at h
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact Prod.ext (endpoint_injective h) rfl
    | succ m =>
      rw [iterate_zero_apply, iterate_succ_apply'] at h
      exact (hs a _ h.symm).elim
  | succ n ih =>
    cases m with
    | zero =>
      rw [iterate_zero_apply, iterate_succ_apply'] at h
      exact (hs b _ h).elim
    | succ m =>
      simp only [iterate_succ_apply'] at h
      have he := ih m (hg h)
      exact congrArg (fun i : Bool × ℕ => (i.1, i.2 + 1)) he

-- Every interval bijection shifts the endpoint rays. Each point off the rays has a
-- predecessor off the rays, so the shift restricts to a permutation there.
private theorem orbit_representation (e : ClosedInterval ≃ OpenInterval) :
    ∃ d : OrbitData, d.advance = toClosed ∘ e := by
  let g := toClosed ∘ e
  have hg : Injective g := toClosed_injective.comp e.injective
  let r : Bool × ℕ ↪ ClosedInterval :=
    ⟨fun i => g^[i.2] (endpoint i.1), iterate_endpoints_injective e⟩
  have hstep (b : Bool) (n : ℕ) : g (r (b, n)) = r (b, n + 1) :=
    (iterate_succ_apply' g n (endpoint b)).symm
  have hstart (b : Bool) : r (b, 0) = endpoint b := rfl
  have hpreserve (x : ((range r)ᶜ : Set ClosedInterval)) : g x.val ∈ (range r)ᶜ := by
    rintro ⟨⟨b, _ | n⟩, he⟩
    · exact ((interior_iff _).mp (e x.val).property b) (he.symm.trans (hstart b))
    · exact x.property ⟨(b, n), hg ((hstep b n).trans he)⟩
  let p : Equiv.Perm ((range r)ᶜ : Set ClosedInterval) :=
    Equiv.ofBijective (fun x => ⟨g x.val, hpreserve x⟩) (by
      constructor
      · intro x y h
        exact Subtype.ext (hg (congrArg Subtype.val h))
      · intro y
        have hy : (y.val : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          (interior_iff y.val).mpr (fun b h => y.property ⟨(b, 0), (hstart b).trans h.symm⟩)
        obtain ⟨x, hx⟩ := (equiv_range e y.val).mpr hy
        have hnot : x ∈ (range r)ᶜ := by
          rintro ⟨⟨b, n⟩, h⟩
          subst x
          exact y.property ⟨(b, n + 1), (hstep b n).symm.trans hx⟩
        exact ⟨⟨x, hnot⟩, Subtype.ext hx⟩)
  let d : OrbitData := ⟨r, hstart, p⟩
  refine ⟨d, funext fun x => ?_⟩
  obtain ⟨z, rfl⟩ := d.coordinates.surjective x
  cases z with
  | inl i =>
    obtain ⟨b, n⟩ := i
    rw [coordinates_inl, advance_ray]
    exact (hstep b n).symm
  | inr z =>
    rw [coordinates_inr, advance_rest]
    rfl

private theorem pull_trace (g : ClosedInterval → ClosedInterval) (U : Set ℝ) :
    ((↑) : ClosedInterval → ℝ) ⁻¹' pull g U = (fun x => (g x : ℝ)) ⁻¹' U := by
  ext x
  change ((x : ℝ) ∈ ((↑) : ClosedInterval → ℝ) '' {y | (g y : ℝ) ∈ U} ∨
    (x : ℝ) ∉ Icc (0 : ℝ) 1) ↔ (g x : ℝ) ∈ U
  simp only [x.property, not_true_eq_false, or_false]
  exact ⟨fun ⟨y, hy, h⟩ => Subtype.val_injective h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem push_image (e : ClosedInterval ≃ OpenInterval) (U : Set ℝ) :
    push (toClosed ∘ e) U = ((↑) : OpenInterval → ℝ) '' {y | (e.symm y : ℝ) ∈ U} := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, by simpa only [mem_ofPred_eq, Equiv.symm_apply_apply] using hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.symm y, hy, by simp [toClosed]⟩

private theorem push_trace (e : ClosedInterval ≃ OpenInterval) (U : Set ℝ) :
    ((↑) : OpenInterval → ℝ) ⁻¹' push (toClosed ∘ e) U =
      (fun y => (e.symm y : ℝ)) ⁻¹' U := by
  rw [push_image, Subtype.val_injective.preimage_image]
  rfl

section
variable [TopologicalSpace ℝ]

private theorem pull_open (e : ClosedInterval ≃ OpenInterval) (he : Continuous e)
    (hC : IsClosed (Icc (0 : ℝ) 1)) {U : Set ℝ} (hU : IsOpen U) :
    IsOpen (pull (toClosed ∘ e) U) := by
  have hpre := hU.preimage (continuous_subtype_val.comp he)
  obtain ⟨V, hV, hv⟩ := isOpen_induced_iff.mp hpre
  change ((↑) : ClosedInterval → ℝ) ⁻¹' V = {x | ((toClosed ∘ e) x : ℝ) ∈ U} at hv
  rw [pull, ← hv, Subtype.image_preimage_coe]
  have hset : (Icc (0 : ℝ) 1 ∩ V) ∪ (Icc (0 : ℝ) 1)ᶜ =
      V ∪ (Icc (0 : ℝ) 1)ᶜ := by
    ext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
  rw [hset]
  exact hV.union hC.isOpen_compl

private theorem push_open (e : ClosedInterval ≃ OpenInterval) (he : Continuous e.symm)
    (hO : IsOpen (Ioo (0 : ℝ) 1)) {U : Set ℝ} (hU : IsOpen U) :
    IsOpen (push (toClosed ∘ e) U) := by
  rw [push_image]
  exact hO.isOpenMap_subtype_val _ (hU.preimage (continuous_subtype_val.comp he))
end

private theorem usual_closed : @IsClosed ℝ usualTopology (Icc (0 : ℝ) 1) := isClosed_Icc
private theorem usual_open : @IsOpen ℝ usualTopology (Ioo (0 : ℝ) 1) := isOpen_Ioo

private theorem orbitTopology_refines (d : OrbitData) (both : Bool) (seed : Set (Set ℝ)) :
    orbitTopology d both seed ≤ usualTopology := by
  intro U hU
  exact GenerateOpen.basic _ ⟨U, Or.inr hU, [], by simp [transport]⟩

-- Use all the opens of the given topology as seeds to recover it exactly.
private theorem generated_of_equiv (t : TopologicalSpace ℝ) (ht : t ≤ usualTopology)
    (both : Bool) (e : ClosedInterval ≃ OpenInterval) :
    let : TopologicalSpace ℝ := t
    Continuous e → (both = true → Continuous e.symm) →
      ∃ d seed, t = orbitTopology d both seed := by
  dsimp only
  let : TopologicalSpace ℝ := t
  intro he hb
  obtain ⟨d, hd⟩ := orbit_representation e
  have hC : IsClosed (Icc (0 : ℝ) 1) :=
    ⟨ht _ usual_closed.isOpen_compl⟩
  have hO : IsOpen (Ioo (0 : ℝ) 1) := ht _ usual_open
  let seed : Set (Set ℝ) := {U | IsOpen U}
  refine ⟨d, seed, le_antisymm (le_generateFrom_iff_subset_isOpen.mpr ?_) ?_⟩
  · rintro U ⟨V, hV, w, hw, rfl⟩
    have hv : IsOpen V := hV.elim id (ht V)
    rw [hd]
    induction w with
    | nil => exact hv
    | cons b w ih =>
      have hopen := ih (fun a ha => hw a (List.mem_cons_of_mem b ha))
      cases b with
      | false => exact pull_open e he hC hopen
      | true =>
        have hboth : both = true := (hw true (by simp)).resolve_left (by decide)
        exact push_open e (hb hboth) hO hopen
  · intro U hU
    exact GenerateOpen.basic _ ⟨U, Or.inl hU, [], by simp [transport]⟩

private theorem step_continuous (d : OrbitData) (both : Bool) (seed : Set (Set ℝ)) :
    let : TopologicalSpace ℝ := orbitTopology d both seed
    Continuous (advanceEquiv d) := by
  let : TopologicalSpace ℝ := orbitTopology d both seed
  apply continuous_induced_rng.mpr
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨V, hV, w, hw, rfl⟩
  apply isOpen_induced_iff.mpr
  refine ⟨pull d.advance (transport d.advance w V), ?_, ?_⟩
  · exact GenerateOpen.basic _ ⟨V, hV, false :: w, by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl rfl
      · exact hw b hb, rfl⟩
  · rw [pull_trace, ← advanceEquiv_spec d]
    rfl

private theorem step_symm_continuous (d : OrbitData) (seed : Set (Set ℝ)) :
    let : TopologicalSpace ℝ := orbitTopology d true seed
    Continuous (advanceEquiv d).symm := by
  let : TopologicalSpace ℝ := orbitTopology d true seed
  apply continuous_induced_rng.mpr
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨V, hV, w, hw, rfl⟩
  apply isOpen_induced_iff.mpr
  refine ⟨push d.advance (transport d.advance w V), ?_, ?_⟩
  · exact GenerateOpen.basic _ ⟨V, hV, true :: w, by simp, rfl⟩
  · rw [← advanceEquiv_spec d]
    exact push_trace _ _

-- The example is the topological sum of this usual open interval and a discrete complement.
private abbrev usualPart : Set ℝ := Ioo (0 : ℝ) (1 / 2)

private abbrev exampleTopology : TopologicalSpace ℝ :=
  coinduced ((↑) : usualPart → ℝ) inferInstance

private theorem example_refines : exampleTopology ≤ usualTopology :=
  continuous_iff_coinduced_le.mp
    (show Continuous ((↑) : usualPart → ℝ) from continuous_subtype_val)

private theorem example_orbits :
    ∃ d : OrbitData, ∀ x : ClosedInterval, (x : ℝ) ∈ usualPart → d.advance x = x := by
  let : Infinite (Ioo (1 / 2 : ℝ) 1) := Set.Ioo.infinite (by norm_num)
  let a := Infinite.natEmbedding (Ioo (1 / 2 : ℝ) 1)
  let code (b : Bool) (n : ℕ) := 2 * n + if b then 1 else 0
  let point (b : Bool) (n : ℕ) : OpenInterval := by
    let z := a (code b n)
    exact ⟨z.val, (by norm_num : (0 : ℝ) < 1 / 2).trans z.property.1, z.property.2⟩
  let r : Bool × ℕ → ClosedInterval
    | (b, 0) => endpoint b
    | (b, n + 1) => toClosed (point b n)
  have hne (b c : Bool) (n : ℕ) : toClosed (point b n) ≠ endpoint c :=
    (interior_iff _).mp (point b n).property c
  have hr : Injective r := by
    rintro ⟨b, n⟩ ⟨c, m⟩ he
    change r (b, n) = r (c, m) at he
    cases n with
    | zero =>
      cases m with
      | zero => exact Prod.ext (endpoint_injective he) rfl
      | succ m => exact (hne c b m he.symm).elim
    | succ n =>
      cases m with
      | zero => exact (hne b c n he).elim
      | succ m =>
        have hcode : code b n = code c m := a.injective
          (Subtype.ext (congrArg (fun z : ClosedInterval => (z : ℝ)) he))
        cases b <;> cases c <;> simp only [code, Bool.false_eq_true, ↓reduceIte] at hcode
        · exact Prod.ext rfl (by omega)
        · omega
        · omega
        · exact Prod.ext rfl (by omega)
  let d : OrbitData := ⟨⟨r, hr⟩, fun _ => rfl, Equiv.refl _⟩
  refine ⟨d, fun x hx => ?_⟩
  have hxout : x ∈ (range d.ray)ᶜ := by
    rintro ⟨⟨b, _ | n⟩, h⟩
    · change endpoint b = x at h
      subst x
      cases b <;> norm_num [usualPart, endpoint] at hx
    · change toClosed (point b n) = x at h
      have hge : (1 / 2 : ℝ) < (x : ℝ) :=
        h ▸ (a (code b n)).property.1
      exact (not_lt_of_ge hge.le) hx.2
  exact advance_rest d ⟨x, hxout⟩

private theorem example_homeomorphism : HasHomeomorphism exampleTopology := by
  obtain ⟨d, hd⟩ := example_orbits
  let e := advanceEquiv d
  have htrace (x : usualPart) : (x : ℝ) ∈ ClosedInterval :=
    ⟨x.property.1.le, x.property.2.le.trans (by norm_num)⟩
  have hpull (U : Set ℝ) :
      ((↑) : usualPart → ℝ) ⁻¹' pull d.advance U = ((↑) : usualPart → ℝ) ⁻¹' U := by
    ext x
    let y : ClosedInterval := ⟨x, htrace x⟩
    change ((y : ℝ) ∈ pull d.advance U) ↔ (y : ℝ) ∈ U
    change y ∈ ((↑) : ClosedInterval → ℝ) ⁻¹' pull d.advance U ↔ (y : ℝ) ∈ U
    rw [pull_trace]
    change (d.advance y : ℝ) ∈ U ↔ (y : ℝ) ∈ U
    rw [hd y x.property]
  have hpush (U : Set ℝ) :
      ((↑) : usualPart → ℝ) ⁻¹' push d.advance U = ((↑) : usualPart → ℝ) ⁻¹' U := by
    ext x
    let y : ClosedInterval := ⟨x, htrace x⟩
    have hy := hd y x.property
    change (y : ℝ) ∈ push d.advance U ↔ (y : ℝ) ∈ U
    constructor
    · rintro ⟨z, hz, heq⟩
      have hz' : d.advance z = y := Subtype.ext heq
      obtain rfl : z = y := advance_injective d (hz'.trans hy.symm)
      exact hz
    · exact fun hx => ⟨y, hx, congrArg (fun z : ClosedInterval => (z : ℝ)) hy⟩
  let : TopologicalSpace ℝ := exampleTopology
  refine ⟨{ toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · apply continuous_induced_rng.mpr
    rw [continuous_def]
    intro U hu
    refine isOpen_induced_iff.mpr ⟨pull d.advance U, ?_, ?_⟩
    · exact isOpen_coinduced.mpr ((hpull U).symm ▸ isOpen_coinduced.mp hu)
    · rw [pull_trace, ← advanceEquiv_spec d]
      rfl
  · apply continuous_induced_rng.mpr
    rw [continuous_def]
    intro U hu
    refine isOpen_induced_iff.mpr ⟨push d.advance U, ?_, ?_⟩
    · exact isOpen_coinduced.mpr ((hpush U).symm ▸ isOpen_coinduced.mp hu)
    · rw [← advanceEquiv_spec d]
      exact push_trace _ _

private theorem example_not_isolated {x : ℝ} (hx : x ∈ usualPart) :
    ¬ @IsOpen ℝ exampleTopology {x} := by
  intro h
  have hpre := isOpen_coinduced.mp h
  have hiso := (isOpen_Ioo : IsOpen usualPart).isOpenMap_subtype_val _ hpre
  rw [Subtype.image_preimage_coe, inter_eq_right.mpr (singleton_subset_iff.mpr hx)] at hiso
  exact not_isOpen_singleton x hiso

private theorem example_no_sequence :
    ¬ ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo (0 : ℝ) 1 ∧ @IsOpen ℝ exampleTopology {s n}) ∧
      Tendsto s atTop (𝓝 (0 : ℝ)) := by
  rintro ⟨s, hs, hlim⟩
  have hsmall := (tendsto_order.mp hlim).2 (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := hsmall.exists
  exact example_not_isolated ⟨(hs n).1.1, hn⟩ (hs n).2

end OMA.S_mo_66687

open OMA.S_mo_66687 in
theorem OMA.solution : type_of% @OMA.S_mo_66687.main := by
  refine ⟨?_, exampleTopology, example_refines, example_homeomorphism, example_no_sequence⟩
  intro t
  constructor
  · constructor
    · rintro ⟨ht, f, hf, hcont⟩
      exact generated_of_equiv t ht false (Equiv.ofBijective f hf) hcont (fun h => Bool.noConfusion h)
    · rintro ⟨d, seed, rfl⟩
      exact ⟨orbitTopology_refines d false seed, advanceEquiv d, (advanceEquiv d).bijective,
        step_continuous d false seed⟩
  · constructor
    · rintro ⟨ht, ⟨e⟩⟩
      exact generated_of_equiv t ht true e.toEquiv e.continuous_toFun
        (fun _ => e.continuous_invFun)
    · rintro ⟨d, seed, rfl⟩
      let : TopologicalSpace ℝ := orbitTopology d true seed
      exact ⟨orbitTopology_refines d true seed,
        ⟨{ toEquiv := advanceEquiv d
           continuous_toFun := step_continuous d true seed
           continuous_invFun := step_symm_continuous d seed }⟩⟩
