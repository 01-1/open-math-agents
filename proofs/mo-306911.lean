import OMAStatements.S_mo_306911
import Mathlib
open OMA.S_mo_306911 Filter

theorem OMA.solution : type_of% @OMA.S_mo_306911.main := by
  classical
  intro X _
  constructor
  · let f (p : Ultrafilter X) : Probability X := ⟨fun s => if s ∈ p then 1 else 0, by
      have he : (∅ : Set X) ∉ p := Ultrafilter.empty_notMem
      have hu : (Set.univ : Set X) ∈ p := Filter.univ_mem
      refine ⟨if_neg he, if_pos hu, fun s => ?_, ?_⟩
      · dsimp only
        split <;> decide
      intro s t hd
      have hn : ¬ (s ∈ p ∧ t ∈ p) := by
        rintro ⟨hs,ht⟩
        have h := Filter.inter_mem (f := p.toFilter) hs ht
        rw [Set.disjoint_iff_inter_eq_empty.mp hd] at h
        exact he h
      dsimp only
      rw [Ultrafilter.union_mem_iff]
      by_cases hs : s ∈ p <;> by_cases ht : t ∈ p <;> simp_all⟩
    have spec (p : Ultrafilter X) (s : Set X) : (f p).1 s = 1 ↔ s ∈ p := by simp [f]
    have inj : Function.Injective f := by
      intro p q h
      exact Ultrafilter.ext fun s => by rw [← spec, h, spec]
    have sur : Function.Surjective f := by
      intro m
      obtain ⟨hz,hu,hb,ha⟩ := m.property
      have mono {s t : Set X} (h : s ⊆ t) : m.val s ≤ m.val t := by
        have he : s ∪ (t \ s) = t := by aesop
        have hd : Disjoint s (t \ s) := Set.disjoint_left.mpr (by aesop)
        have H := ha _ _ hd
        rw [he] at H
        omega
      have comp (s : Set X) : m.val s + m.val sᶜ = 1 := by simp [← ha s sᶜ disjoint_compl_right, hu]
      let F : Filter X := { sets := {s | m.val s = 1}, univ_sets := hu, sets_of_superset := by
                              intro s t hs hst
                              change m.val s = 1 at hs
                              change m.val t = 1
                              have := mono hst
                              have := hb t
                              omega
                            inter_sets := by
                              intro s t hs ht
                              change m.val s = 1 at hs
                              change m.val t = 1 at ht
                              change m.val (s ∩ t) = 1
                              have hl : s \ t ⊆ tᶜ := by aesop
                              have := mono hl
                              have := comp t
                              have hd : Disjoint (s ∩ t) (s \ t) := Set.disjoint_left.mpr (by aesop)
                              have he : (s ∩ t) ∪ (s \ t) = s := by aesop
                              have H := ha _ _ hd
                              rw [he] at H
                              omega }
      haveI : F.NeBot := Filter.neBot_iff.mpr (fun h => by
        have hh := Filter.empty_mem_iff_bot.mpr h
        change m.val ∅ = 1 at hh
        omega)
      obtain ⟨p,hp⟩ := Ultrafilter.exists_le F
      refine ⟨p, Subtype.ext (funext fun s => ?_)⟩
      by_cases h : m.val s = 1
      · have hs : s ∈ p := hp (show s ∈ F from h)
        exact (spec p s).2 hs |>.trans h.symm
      · have hc : sᶜ ∈ F := by change m.val sᶜ = 1; have := comp s; omega
        have hc' : sᶜ ∈ p := hp hc
        have hs : s ∉ p := Ultrafilter.compl_mem_iff_notMem.mp hc'
        have := hb s
        simp [f, hs]; omega
    exact ⟨Equiv.ofBijective f ⟨inj,sur⟩, spec⟩
  constructor
  · intro hD
    let u : X → Ultrafilter X := pure
    have hu : Continuous u := continuous_of_discreteTopology
    let a := stoneCechExtend hu
    let b := Ultrafilter.extend (stoneCechUnit (α := X))
    have ha : Continuous a := continuous_stoneCechExtend hu
    have hb : Continuous b := continuous_ultrafilter_extend _
    have hau : a ∘ stoneCechUnit = u := stoneCechExtend_extends hu
    have hbu : b ∘ u = stoneCechUnit := by ext x; simp [b,u]
    have hd : DenseRange u := denseRange_pure
    have h1 : b ∘ a = id := denseRange_stoneCechUnit.equalizer (hb.comp ha) continuous_id (by rw [Function.comp_assoc,hau,hbu]; rfl)
    have h2 : a ∘ b = id := hd.equalizer (ha.comp hb) continuous_id (by rw [Function.comp_assoc,hbu,hau]; rfl)
    exact ⟨⟨⟨a,b,congrFun h1,congrFun h2⟩,ha,hb⟩,congrFun hau⟩
  · rintro ⟨e,he⟩
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    have hc := (ultrafilter_isOpen_basic ({x} : Set X)).preimage (e.continuous.comp continuous_stoneCechUnit)
    have h : (e ∘ stoneCechUnit) ⁻¹' {p : Ultrafilter X | ({x} : Set X) ∈ p} = {x} := by
      ext y
      change (({x} : Set X) ∈ e (stoneCechUnit y)) ↔ _
      rw [he]
      rfl
    rwa [h] at hc
