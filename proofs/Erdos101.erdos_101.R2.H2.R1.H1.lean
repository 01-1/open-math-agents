import OMAReductions.R_Erdos101_erdos_101_R2_H2_R1
import Mathlib

/-!
# Double anchoring by triangle removal

This uses the two applications of triangle removal in @ubuwaits's PR #23304,
adapted to this step by @JarethWayneHill (desk note #126988).
Slicing the shadow triples by one coordinate gives a real-valued average.
Projecting a large fiber back to genuine records works for both coordinates.
-/

namespace TriangleAnchors

open Finset Fintype SimpleGraph TripartiteFromTriangles

variable {P : Type*}

/-- Three projected pair edges, possibly supplied by different records. -/
def shadowAt (T : Finset (P × P × P)) (x y z : P) : Prop :=
  (∃ w, (x,y,w) ∈ T) ∧ (∃ w, (x,w,z) ∈ T) ∧ (∃ w, (w,y,z) ∈ T)

theorem shadow_mono {T U : Finset (P × P × P)} (h : T ⊆ U) {x y z : P}
    (hT : shadowAt T x y z) : shadowAt U x y z := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := hT
  exact ⟨⟨u,h hu⟩,⟨v,h hv⟩,⟨w,h hw⟩⟩

noncomputable def shadows [Fintype P] (T : Finset (P × P × P)) : Finset (P × P × P) := by
  classical
  exact univ.filter fun t => shadowAt T t.1 t.2.1 t.2.2

theorem many_shadows [Fintype P] (T : Finset (P × P × P)) [ExplicitDisjoint T]
    (δ : ℝ) (hδ : 0 < δ) (hT : δ * (Fintype.card P : ℝ)^2 ≤ T.card) :
    triangleRemovalBound (δ / 9) * (Fintype.card P : ℝ)^3 ≤ (shadows T).card := by
  classical
  have hsz := (farFromTriangleFree (t := T) (ε := δ/9) (by
    push_cast
    nlinarith only [hT])).le_card_cliqueFinset
  have hsub : (graph T).cliqueFinset 3 ⊆ (shadows T).map toTriangle := by
    intro s hs
    obtain ⟨u,v,w, huv,huw,hvw,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨x,y,z,he,hxy,hxz,hyz⟩ := graph_triple huv huw hvw
    apply mem_map.mpr
    refine ⟨(x,y,z),?_,he⟩
    apply mem_filter.mpr
    exact ⟨mem_univ _,Graph.in₀₁_iff.mp hxy,Graph.in₀₂_iff.mp hxz,Graph.in₁₂_iff.mp hyz⟩
  have hsize : (((graph T).cliqueFinset 3).card : ℝ) ≤ (shadows T).card := by
    norm_cast
    simpa using card_le_card hsub
  simp only [Fintype.card_sum, Nat.cast_add] at hsz
  have := mul_nonneg (triangleRemovalBound_pos (by positivity : 0 < δ/9)).le
    (pow_nonneg (Nat.cast_nonneg (Fintype.card P)) 3)
  nlinarith



private theorem anchor [Fintype P] [Nonempty P] (T : Finset (P × P × P))
    [ExplicitDisjoint T] {δ : ℝ} (hδ : 0 < δ) (hd : δ * (Fintype.card P : ℝ)^2 ≤ T.card)
    (role : P × P × P → P) (replace : P → P × P × P → P × P × P)
    (cover : ∀ x y z, shadowAt T x y z → ∃ t ∈ T, replace (role (x,y,z)) t = (x,y,z)) :
    ∃ (v : P) (U : Finset (P × P × P)), U ⊆ T ∧
      triangleRemovalBound (δ/9) * (Fintype.card P : ℝ)^2 ≤ U.card ∧
      ∀ t ∈ U, shadowAt T (replace v t).1 (replace v t).2.1 (replace v t).2.2 := by
  classical
  let Q := shadows T
  have mass := many_shadows T δ hδ hd
  obtain ⟨v, _, hv⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := Q) (f := role) (fun _ _ => mem_univ _) univ_nonempty
    (b := triangleRemovalBound (δ/9) * (Fintype.card P : ℝ)^2) (by
      simp only [card_univ, nsmul_eq_mul]
      nlinarith only [mass])
  let U := T.filter fun t => replace v t ∈ Q
  refine ⟨v, U, filter_subset _ _, hv.trans ?_, fun t ht => (mem_filter.mp (mem_filter.mp ht).2).2⟩
  have inclusion : Q.filter (fun t => role t = v) ⊆ U.image (replace v) := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hq, hr⟩ := mem_filter.mp h
    obtain ⟨t, ht, eq⟩ := cover x y z (mem_filter.mp hq).2
    rw [hr] at eq
    exact mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, eq ▸ hq⟩, eq⟩
  exact_mod_cast (card_le_card inclusion).trans card_image_le

end TriangleAnchors

open TriangleAnchors SimpleGraph SimpleGraph.TripartiteFromTriangles

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H2_R1.H1 := by
  classical
  intro δ hδ
  have pos := triangleRemovalBound_pos (div_pos hδ (by norm_num : (0:ℝ)<9))
  refine ⟨triangleRemovalBound (triangleRemovalBound (δ/9)/9),
    triangleRemovalBound_pos (div_pos pos (by norm_num)), ?_⟩
  intro S hS T hd size
  let : Nonempty S := hS.to_subtype
  obtain ⟨y, U, sub, dense, hy⟩ := anchor T hδ (by simpa using size)
    (fun t => t.2.1) (fun y t => (t.1,y,t.2.2)) (by
      intro x y z h
      obtain ⟨w, hw⟩ := h.2.1
      exact ⟨(x,w,z), hw, rfl⟩)
  have : ExplicitDisjoint U :=
    ⟨fun _ _ _ _ h h' => hd.inj₀ (sub h) (sub h'),
     fun _ _ _ _ h h' => hd.inj₁ (sub h) (sub h'),
     fun _ _ _ _ h h' => hd.inj₂ (sub h) (sub h')⟩
  obtain ⟨z, V, sub', dense', hz⟩ := anchor U pos dense
    (fun t => t.2.2) (fun z t => (t.1,t.2.1,z)) (by
      intro x y z h
      obtain ⟨w, hw⟩ := h.1
      exact ⟨(x,y,w), hw, rfl⟩)
  refine ⟨y,z,V,sub'.trans sub,by simpa using dense',?_⟩
  intro t ht
  have a := hy t (sub' ht)
  have b := shadow_mono sub (hz t ht)
  obtain ⟨w, hw⟩ := (hz t ht).2.1
  exact ⟨a,b,a.1,b.2.1,(hy (t.1,w,z) hw).2.2⟩

