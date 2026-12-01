import OMAStatements.S_mo_261530

/-!
The closure of a Farey face is the intersection of at most four half-planes.
Within each quadrant of integer coefficient vectors, the affine form with the least
positive value at a chosen point of the face suffices. Subtracting this form produces
another allowable form with a smaller positive value.
-/

namespace OMA.FareyFaces

open Set OMA.S_mo_261530
open scoped Topology BigOperators

private abbrev Plane := ℝ × ℝ
private abbrev square : Set Plane := Icc 0 1 ×ˢ Icc 0 1
private abbrev openSquare : Set Plane := Ioo 0 1 ×ˢ Ioo 0 1

private structure Form where
  u : ℤ
  v : ℤ
  w : ℤ
  deriving DecidableEq

private def Form.eval (a : Form) (p : Plane) : ℝ :=
  (a.u : ℝ) * p.1 + (a.v : ℝ) * p.2 + (a.w : ℝ)

private def Form.sub (a b : Form) : Form := ⟨a.u - b.u, a.v - b.v, a.w - b.w⟩

private lemma Form.eval_sub (a b : Form) (p : Plane) :
    (a.sub b).eval p = a.eval p - b.eval p := by
  simp [Form.eval, Form.sub]
  ring

private lemma Form.continuous_eval (a : Form) : Continuous a.eval := by
  unfold Form.eval
  fun_prop

private lemma Form.eval_combo (a : Form) (p q : Plane) (s t : ℝ) (hst : s + t = 1) :
    a.eval (s • p + t • q) = s * a.eval p + t * a.eval q := by
  simp only [Form.eval, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination -(a.w : ℝ) * hst

private def Allowed (m n : ℕ) (a : Form) : Prop :=
  |a.u| ≤ max (m : ℤ) 1 ∧ |a.v| ≤ max (n : ℤ) 1 ∧
    (m ≠ 0 ∧ n ≠ 0 ∨ a.u = 0 ∨ a.v = 0)

/-- The four half-open quadrants assign the four coordinate rays to distinct classes. -/
private def quadrant (a : Form) : Bool × Bool :=
  (decide (0 < a.u ∨ a.u = 0 ∧ a.v < 0), decide (0 < a.v ∨ a.v = 0 ∧ 0 < a.u))

private lemma allowed_sub {m n : ℕ} {a b : Form} (ha : Allowed m n a) (hb : Allowed m n b)
    (h : quadrant a = quadrant b) : Allowed m n (a.sub b) := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [quadrant, decide_eq_decide] at h₁ h₂
  simp only [Allowed, Form.sub, abs_le] at ha hb ⊢
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  omega

private lemma allowed_of_bounds {m n : ℕ} {a : Form}
    (hu : |a.u| ≤ (m : ℤ)) (hv : |a.v| ≤ (n : ℤ)) : Allowed m n a := by
  refine ⟨hu.trans (le_max_left ..), hv.trans (le_max_left ..), ?_⟩
  simp only [abs_le] at hu hv
  omega

private lemma allowed_cases {m n : ℕ} {a : Form} (ha : Allowed m n a) :
    (|a.u| ≤ (m : ℤ) ∧ |a.v| ≤ (n : ℤ)) ∨
      (|a.u| ≤ 1 ∧ a.v = 0) ∨ (a.u = 0 ∧ |a.v| ≤ 1) := by
  simp only [Allowed, abs_le] at ha ⊢
  omega

private lemma openSquare_eq_interior : interior square = openSquare := by
  rw [interior_prod_eq, interior_Icc]

private lemma square_closed : IsClosed square := isClosed_Icc.prod isClosed_Icc

private lemma exists_ray_outside {p d : Plane} (hp : p ∈ openSquare) (hd : d ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ p + t • d ∉ square := by
  have coord {x v : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hv : v ≠ 0) :
      ∃ t : ℝ, 0 ≤ t ∧ x + t * v ∉ Icc (0 : ℝ) 1 := by
    refine ⟨2 / |v|, by positivity, ?_⟩
    intro ht
    have hle : |(2 / |v|) * v| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hx.2, ht.1], by linarith [hx.1, ht.2]⟩
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / |v|),
      div_mul_cancel₀ _ (abs_ne_zero.mpr hv)] at hle
    norm_num at hle
  by_cases h : d.1 = 0
  · have hd₂ : d.2 ≠ 0 := fun h' => hd (Prod.ext h h')
    obtain ⟨t, ht, hout⟩ := coord hp.2 hd₂
    exact ⟨t, ht, fun hsq => hout hsq.2⟩
  · obtain ⟨t, ht, hout⟩ := coord hp.1 h
    exact ⟨t, ht, fun hsq => hout hsq.1⟩

private lemma exists_ray_border {p d : Plane} (hp : p ∈ openSquare) (hd : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • d ∈ border := by
  let ray : Set Plane := (fun t : ℝ => p + t • d) '' Ici 0
  have hconn : IsPreconnected ray :=
    (convex_Ici (𝕜 := ℝ) (0 : ℝ)).isPreconnected.image _ (by fun_prop)
  have hp' : p ∈ interior square := openSquare_eq_interior.symm ▸ hp
  have hpray : p ∈ ray := ⟨0, self_mem_Ici, by simp⟩
  by_contra! h
  have hsub : closure (interior square) ∩ ray ⊆ interior square := by
    rintro q ⟨hcl, ⟨t, ht, rfl⟩⟩
    have hsq : p + t • d ∈ square := closure_minimal interior_subset square_closed hcl
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | ht'
    · simpa using hp'
    · by_contra hi
      exact h t ht' (show p + t • d ∈ frontier square from ⟨subset_closure hsq, hi⟩)
  obtain ⟨t, ht, hout⟩ := exists_ray_outside hp hd
  exact hout (interior_subset (hconn.subset_of_closure_inter_subset isOpen_interior
    ⟨p, hpray, hp'⟩ hsub ⟨t, ht, rfl⟩))

private lemma Form.exists_tangent (a : Form) :
    ∃ d : Plane, d ≠ 0 ∧ ∀ (q : Plane) (t : ℝ), a.eval (q + t • d) = a.eval q := by
  by_cases h : a.u = 0 ∧ a.v = 0
  · exact ⟨(1, 0), by simp, by simp [Form.eval, h.1, h.2]⟩
  · refine ⟨(-(a.v : ℝ), (a.u : ℝ)), ?_, ?_⟩
    · intro he
      have hu := congrArg Prod.snd he
      have hv := congrArg Prod.fst he
      simp at hu hv
      exact h ⟨hu, hv⟩
    · intro q t
      simp [Form.eval]
      ring

private lemma line_border_encard (a : Form) {p : Plane} (hp : p ∈ openSquare)
    (hzero : a.eval p = 0) : 2 ≤ ({q | a.eval q = 0} ∩ border).encard := by
  obtain ⟨d, hd, hdir⟩ := a.exists_tangent
  have heval (t : ℝ) : a.eval (p + t • d) = 0 := (hdir p t).trans hzero
  obtain ⟨t, ht, htp⟩ := exists_ray_border hp hd
  obtain ⟨s, hs, hsp⟩ := exists_ray_border hp (neg_ne_zero.mpr hd)
  have hsp' : p + (-s) • d ∈ border := by simpa only [smul_neg, neg_smul] using hsp
  have hne : p + t • d ≠ p + (-s) • d := by
    intro he
    have hz : (t - (-s)) • d = 0 := by rw [sub_smul, add_left_cancel he, sub_self]
    exact hd ((smul_eq_zero.mp hz).resolve_left (by linarith))
  rw [← Set.encard_pair hne]
  exact Set.encard_le_encard
    (Set.insert_subset_iff.mpr ⟨⟨heval t, htp⟩, Set.singleton_subset_iff.mpr ⟨heval (-s), hsp'⟩⟩)

private lemma no_farey_line {m n : ℕ} {p : Plane} (hp : p ∈ faceRegion m n)
    {L : Set Plane} (hL : IsFareyLine m n L) : p ∉ L := by
  intro h
  exact hp.2 (mem_iUnion.mpr ⟨L, mem_iUnion.mpr ⟨hL, h⟩⟩)

private lemma eval_eq_zero {m n : ℕ} {p : Plane} (hp : p ∈ faceRegion m n)
    {a : Form} (ha : Allowed m n a) (hz : a.eval p = 0) : a = ⟨0, 0, 0⟩ := by
  have axis {c w : ℤ} {x : ℝ} (hc : |c| ≤ 1) (hx : x ∈ Ioo (0 : ℝ) 1)
      (he : (c : ℝ) * x + (w : ℝ) = 0) : c = 0 ∧ w = 0 := by
    have hc' : c = -1 ∨ c = 0 ∨ c = 1 := by have := abs_le.mp hc; omega
    rcases hc' with rfl | rfl | rfl
    · have hw₀ : (0 : ℝ) < (w : ℝ) := by push_cast at he; linarith [hx.1]
      have hw₁ : (w : ℝ) < 1 := by push_cast at he; linarith [hx.2]
      have h₀ : 0 < w := by exact_mod_cast hw₀
      have h₁ : w < 1 := by exact_mod_cast hw₁
      omega
    · simpa using he
    · have hw₀ : (-1 : ℝ) < (w : ℝ) := by push_cast at he; linarith [hx.2]
      have hw₁ : (w : ℝ) < 0 := by push_cast at he; linarith [hx.1]
      have h₀ : (-1 : ℤ) < w := by exact_mod_cast hw₀
      have h₁ : w < 0 := by exact_mod_cast hw₁
      omega
  have hsq : p ∈ openSquare := hp.1
  rcases a with ⟨u, v, w⟩
  rcases allowed_cases ha with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · by_cases h : u ≠ 0 ∨ v ≠ 0
    · have hL : IsFareyLine m n {q : Plane | (⟨u, v, w⟩ : Form).eval q = 0} :=
        ⟨u, v, w, h, hu, hv, rfl, line_border_encard ⟨u, v, w⟩ hsq hz⟩
      exact (no_farey_line hp hL hz).elim
    · push Not at h
      obtain ⟨rfl, rfl⟩ := h
      simp [Form.eval] at hz
      rw [hz]
  · change v = 0 at hv
    subst v
    obtain ⟨h₁, h₂⟩ := axis (c := u) (w := w) hu hsq.1 (by simpa [Form.eval] using hz)
    rw [h₁, h₂]
  · change u = 0 at hu
    subst u
    obtain ⟨h₁, h₂⟩ := axis (c := v) (w := w) hv hsq.2 (by simpa [Form.eval] using hz)
    rw [h₁, h₂]

private def Candidate (m n : ℕ) (p : Plane) (a : Form) : Prop :=
  Allowed m n a ∧ 0 < a.eval p ∧ a.eval p ≤ 1

private lemma finite_candidates (m n : ℕ) (p : Plane) : {a | Candidate m n p a}.Finite := by
  let M : ℤ := max (m : ℤ) 1
  let N : ℤ := max (n : ℤ) 1
  have hbox : (Icc (-M) M ×ˢ Icc (-N) N).Finite := (finite_Icc _ _).prod (finite_Icc _ _)
  refine Set.Finite.of_finite_image (f := fun a => (a.u, a.v)) (hbox.subset ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨abs_le.mp ha.1.1, abs_le.mp ha.1.2.1⟩
  · intro a ha b hb h
    obtain ⟨_, ha₀, ha₁⟩ : Candidate m n p a := ha
    obtain ⟨_, hb₀, hb₁⟩ : Candidate m n p b := hb
    rcases a with ⟨u, v, w⟩
    rcases b with ⟨u', v', w'⟩
    change (u, v) = (u', v') at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hw : w = w' := by
      simp only [Form.eval] at ha₀ ha₁ hb₀ hb₁
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgap : (w : ℝ) + 1 ≤ (w' : ℝ) := by exact_mod_cast (show w + 1 ≤ w' by omega)
        linarith
      · have hgap : (w' : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast (show w' + 1 ≤ w by omega)
        linarith
    rw [hw]

private noncomputable def candidates (m n : ℕ) (p : Plane) : Finset Form :=
  (finite_candidates m n p).toFinset

private lemma mem_candidates {m n : ℕ} {p : Plane} {a : Form} :
    a ∈ candidates m n p ↔ Candidate m n p a :=
  Set.Finite.mem_toFinset _

private def strictCell (s : Finset Form) : Set Plane := {q | ∀ a ∈ s, 0 < a.eval q}

private def weakCell (s : Finset Form) : Set Plane := {q | ∀ a ∈ s, 0 ≤ a.eval q}

private lemma strictCell_open (s : Finset Form) : IsOpen (strictCell s) := by
  convert isOpen_biInter_finset (s := s) (f := fun a => {q | 0 < a.eval q})
      (fun a _ => isOpen_lt continuous_const a.continuous_eval) using 1
  ext
  simp [strictCell]

private lemma weakCell_closed (s : Finset Form) : IsClosed (weakCell s) := by
  convert isClosed_iInter (fun a : Form => isClosed_iInter (fun _ : a ∈ s =>
    isClosed_le (f := fun _ : Plane => (0 : ℝ)) continuous_const a.continuous_eval)) using 1
  ext
  simp [weakCell]

private lemma strictCell_convex (s : Finset Form) : Convex ℝ (strictCell s) := by
  intro p hp q hq u v hu hv huv a ha
  rw [a.eval_combo p q u v huv]
  have hp' : 0 < a.eval p := hp a ha
  have hq' : 0 < a.eval q := hq a ha
  by_cases h : 0 < u
  · exact add_pos_of_pos_of_nonneg (mul_pos h hp') (mul_nonneg hv hq'.le)
  · have hv' : 0 < v := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hu hp'.le) (mul_pos hv' hq')

private lemma weakCell_convex (s : Finset Form) : Convex ℝ (weakCell s) := by
  intro p hp q hq u v hu hv huv a ha
  rw [a.eval_combo p q u v huv]
  exact add_nonneg (mul_nonneg hu (hp a ha)) (mul_nonneg hv (hq a ha))

private lemma closure_strictCell {s : Finset Form} {p : Plane} (hp : p ∈ strictCell s) :
    closure (strictCell s) = weakCell s := by
  refine Subset.antisymm (closure_minimal (fun q hq a ha => (hq a ha).le) (weakCell_closed s)) ?_
  intro q hq
  apply closure_mono (t := strictCell s) (s := openSegment ℝ q p) ?_
    (segment_subset_closure_openSegment (left_mem_segment ℝ q p))
  rintro _ ⟨u, v, hu, hv, huv, rfl⟩ a ha
  rw [a.eval_combo q p u v huv]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le (hq a ha)) (mul_pos hv (hp a ha))

private lemma allowed_horizontal (m n : ℕ) {u w : ℤ} (hu : |u| ≤ 1) :
    Allowed m n ⟨u, 0, w⟩ := by
  refine ⟨hu.trans (le_max_right ..), ?_, Or.inr (Or.inr rfl)⟩
  simp

private lemma allowed_vertical (m n : ℕ) {v w : ℤ} (hv : |v| ≤ 1) :
    Allowed m n ⟨0, v, w⟩ := by
  refine ⟨?_, hv.trans (le_max_right ..), Or.inr (Or.inl rfl)⟩
  simp

private lemma strictCell_subset_face {m n : ℕ} {p : Plane} (hp : p ∈ faceRegion m n) :
    strictCell (candidates m n p) ⊆ faceRegion m n := by
  intro q hq
  have hp' : p ∈ openSquare := hp.1
  have hpos (a : Form) (ha : Allowed m n a) (hpa : 0 < a.eval p) (hpa' : a.eval p ≤ 1) :
      0 < a.eval q := hq a (mem_candidates.mpr ⟨ha, hpa, hpa'⟩)
  have hqx₀ := hpos ⟨1, 0, 0⟩ (allowed_horizontal m n (by norm_num))
    (by simpa [Form.eval] using hp'.1.1) (by simpa [Form.eval] using hp'.1.2.le)
  have hqx₁ := hpos ⟨-1, 0, 1⟩ (allowed_horizontal m n (by norm_num))
    (by norm_num [Form.eval]; linarith [hp'.1.2]) (by norm_num [Form.eval]; linarith [hp'.1.1])
  have hqy₀ := hpos ⟨0, 1, 0⟩ (allowed_vertical m n (by norm_num))
    (by simpa [Form.eval] using hp'.2.1) (by simpa [Form.eval] using hp'.2.2.le)
  have hqy₁ := hpos ⟨0, -1, 1⟩ (allowed_vertical m n (by norm_num))
    (by norm_num [Form.eval]; linarith [hp'.2.2]) (by norm_num [Form.eval]; linarith [hp'.2.1])
  have hqsq : q ∈ openSquare := by
    norm_num [Form.eval] at hqx₀ hqx₁ hqy₀ hqy₁
    exact ⟨⟨hqx₀, by linarith⟩, ⟨hqy₀, by linarith⟩⟩
  have sign (a : Form) (ha : Allowed m n a) (hpa : 0 < a.eval p) : 0 < a.eval q := by
    let k : ℤ := ⌈a.eval p⌉ - 1
    let b : Form := a.sub ⟨0, 0, k⟩
    have hb : Allowed m n b := by simpa [b, Allowed, Form.sub] using ha
    have heval (z : Plane) : b.eval z = a.eval z - (k : ℝ) := by
      rw [Form.eval_sub]
      simp [Form.eval]
    have hpb₀ : 0 < b.eval p := by
      rw [heval]
      simp only [k, Int.cast_sub, Int.cast_one]
      linarith [Int.ceil_lt_add_one (a.eval p)]
    have hpb₁ : b.eval p ≤ 1 := by
      rw [heval]
      simp only [k, Int.cast_sub, Int.cast_one]
      linarith [Int.le_ceil (a.eval p)]
    have hqb := hpos b hb hpb₀ hpb₁
    rw [heval] at hqb
    have hk : 0 ≤ k := sub_nonneg.mpr (Int.one_le_ceil_iff.mpr hpa)
    linarith [(show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)]
  refine ⟨hqsq, ?_⟩
  intro h
  obtain ⟨L, h⟩ := mem_iUnion.mp h
  obtain ⟨hL, hqL⟩ := mem_iUnion.mp h
  have hpL := no_farey_line hp hL
  obtain ⟨u, v, w, _, hu, hv, rfl, _⟩ := hL
  let a : Form := ⟨u, v, w⟩
  have hqz : a.eval q = 0 := hqL
  have hpz : a.eval p ≠ 0 := hpL
  rcases lt_or_gt_of_ne hpz with hn | hposp
  · let b : Form := ⟨-u, -v, -w⟩
    have hb := allowed_of_bounds (a := b) (m := m) (n := n)
      (by simpa [b] using hu) (by simpa [b] using hv)
    have he (z : Plane) : b.eval z = -a.eval z := by
      simp [a, b, Form.eval]
      ring
    have hqb := sign b hb (by rw [he]; linarith)
    rw [he, hqz] at hqb
    linarith
  · exact (sign a (allowed_of_bounds hu hv) hposp).ne' hqz

private lemma p_mem_strictCell (m n : ℕ) (p : Plane) : p ∈ strictCell (candidates m n p) :=
  fun _ ha => (mem_candidates.mp ha).2.1

/-- The convex sign-cell argument generalizes the Farey fan lemma in oeis-a005598.lean by
Pavel Pleskov. -/
private lemma component_eq_strictCell {m n : ℕ} {p : Plane} (hp : p ∈ faceRegion m n) :
    connectedComponentIn (faceRegion m n) p = strictCell (candidates m n p) := by
  refine Subset.antisymm ?_
    ((strictCell_convex _).isPreconnected.subset_connectedComponentIn
      (p_mem_strictCell m n p) (strictCell_subset_face hp))
  intro q hq a ha
  have hpa := mem_candidates.mp ha
  refine isPreconnected_connectedComponentIn.lt_of_ne a.continuous_eval.continuousOn ?_
    ⟨p, mem_connectedComponentIn hp, hpa.2.1⟩ hq
  intro z hz he
  have ha0 := eval_eq_zero (connectedComponentIn_subset _ _ hz) hpa.1 he
  have hpos := hpa.2.1
  rw [ha0] at hpos
  norm_num [Form.eval] at hpos

private lemma eq_of_quadrant_of_eval_eq {m n : ℕ} {p : Plane} (hp : p ∈ faceRegion m n)
    {a b : Form} (ha : Allowed m n a) (hb : Allowed m n b)
    (hquad : quadrant a = quadrant b) (he : a.eval p = b.eval p) : a = b := by
  have hz : (a.sub b).eval p = 0 := by rw [Form.eval_sub, he, sub_self]
  have h := eval_eq_zero hp (allowed_sub ha hb hquad) hz
  cases a
  cases b
  simp only [Form.sub, Form.mk.injEq, sub_eq_zero] at h ⊢
  exact h

private noncomputable def representatives (p : Plane) (s : Finset Form) : Finset Form := by
  classical
  exact s.filter fun a => ∀ b ∈ s, quadrant a = quadrant b → a.eval p ≤ b.eval p

private lemma mem_representatives {p : Plane} {s : Finset Form} {a : Form} :
    a ∈ representatives p s ↔
      a ∈ s ∧ ∀ b ∈ s, quadrant a = quadrant b → a.eval p ≤ b.eval p := by
  classical
  exact Finset.mem_filter

private lemma representatives_card {m n : ℕ} {p : Plane} (hp : p ∈ faceRegion m n) :
    (representatives p (candidates m n p)).card ≤ 4 := by
  let s := representatives p (candidates m n p)
  have hinj : Set.InjOn quadrant (↑s : Set Form) := by
    intro a ha b hb h
    obtain ⟨ha₀, ha₁⟩ := mem_representatives.mp ha
    obtain ⟨hb₀, hb₁⟩ := mem_representatives.mp hb
    exact eq_of_quadrant_of_eval_eq hp (mem_candidates.mp ha₀).1 (mem_candidates.mp hb₀).1 h
      (le_antisymm (ha₁ b hb₀ h) (hb₁ a ha₀ h.symm))
  calc
    s.card = (s.image quadrant).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Bool × Bool)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = 4 := by simp [Fintype.card_prod]

/-- A least violation cannot have a smaller representative in its quadrant, since subtraction
would give a smaller violation. -/
private lemma weakCell_eq_representatives {m n : ℕ} {p : Plane} (hp : p ∈ faceRegion m n) :
    weakCell (candidates m n p) = weakCell (representatives p (candidates m n p)) := by
  classical
  let s := candidates m n p
  refine Subset.antisymm (fun q hq a ha => hq a (mem_representatives.mp ha).1) ?_
  intro q hq
  by_contra hnot
  change ¬ (∀ a ∈ s, 0 ≤ a.eval q) at hnot
  push Not at hnot
  let bad := s.filter fun a => a.eval q < 0
  have hbad : bad.Nonempty := by
    obtain ⟨a, ha, hlt⟩ := hnot
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩⟩
  obtain ⟨a, habad, hamin⟩ := bad.exists_min_image (fun a => a.eval p) hbad
  obtain ⟨ha, haqt⟩ := Finset.mem_filter.mp habad
  let group := s.filter fun b => quadrant b = quadrant a
  have hgroup : group.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨b, hbgroup, hbmin⟩ := group.exists_min_image (fun a => a.eval p) hgroup
  obtain ⟨hb, hba⟩ := Finset.mem_filter.mp hbgroup
  have hbRep : b ∈ representatives p s := by
    refine mem_representatives.mpr ⟨hb, fun c hc hbc => hbmin c ?_⟩
    exact Finset.mem_filter.mpr ⟨hc, hbc.symm.trans hba⟩
  have hbq : 0 ≤ b.eval q := hq b hbRep
  have ha' := mem_candidates.mp ha
  have hb' := mem_candidates.mp hb
  have habp : b.eval p < a.eval p := by
    refine lt_of_le_of_ne (hbmin a (Finset.mem_filter.mpr ⟨ha, rfl⟩)) ?_
    intro he
    have h := eq_of_quadrant_of_eval_eq hp hb'.1 ha'.1 hba he
    exact (not_lt_of_ge (h ▸ hbq)) haqt
  let c := a.sub b
  have hc : c ∈ s := by
    refine mem_candidates.mpr ⟨allowed_sub ha'.1 hb'.1 hba.symm, ?_⟩
    rw [Form.eval_sub]
    exact ⟨sub_pos.mpr habp, (sub_le_self _ hb'.2.1.le).trans ha'.2.2⟩
  have hcbad : c ∈ bad :=
    Finset.mem_filter.mpr ⟨hc, by rw [Form.eval_sub]; linarith⟩
  have hmin := hamin c hcbad
  change a.eval p ≤ (a.sub b).eval p at hmin
  rw [Form.eval_sub] at hmin
  linarith [hb'.2.1]

/-- An extreme point must satisfy at least two of the bounding equations. -/
private lemma two_active {s : Finset Form} {q : Plane}
    (hq : q ∈ (weakCell s).extremePoints ℝ) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ a.eval q = 0 ∧ b.eval q = 0 := by
  classical
  by_contra hab
  have hone : ∃ a : Form, ∀ b ∈ s, b.eval q = 0 → b = a := by
    by_cases h : ∃ a ∈ s, a.eval q = 0
    · obtain ⟨a, ha, hza⟩ := h
      exact ⟨a, fun b hb hzb => by
        by_contra hba
        exact hab ⟨a, ha, b, hb, Ne.symm hba, hza, hzb⟩⟩
    · exact ⟨⟨0, 0, 0⟩, fun b hb hzb => (h ⟨b, hb, hzb⟩).elim⟩
  obtain ⟨a, ha⟩ := hone
  obtain ⟨d, hd, heval⟩ := a.exists_tangent
  let pos := s.filter fun b => 0 < b.eval q
  have hqpos : q ∈ strictCell pos := fun b hb => (Finset.mem_filter.mp hb).2
  have hopen : IsOpen ((fun t : ℝ => q + t • d) ⁻¹' strictCell pos) :=
    (strictCell_open pos).preimage (by fun_prop)
  have hzero : (0 : ℝ) ∈ (fun t : ℝ => q + t • d) ⁻¹' strictCell pos := by
    simpa only [mem_preimage, zero_smul, add_zero] using hqpos
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let t : ℝ := ε / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have htε : t < ε := by dsimp [t]; linarith
  have hmove (v : ℝ) (hv : |v| = t) : q + v • d ∈ weakCell s := by
    have hvball : v ∈ Metric.ball 0 ε := by simpa [Metric.mem_ball, Real.dist_eq, hv] using htε
    have hvpos : q + v • d ∈ strictCell pos := hball hvball
    intro b hb
    by_cases h : b.eval q = 0
    · have he : b.eval (q + v • d) = b.eval q := by rw [ha b hb h, heval]
      rw [he, h]
    · have hbpos : b ∈ pos := Finset.mem_filter.mpr ⟨hb, lt_of_le_of_ne (hq.1 b hb) (Ne.symm h)⟩
      exact (hvpos b hbpos).le
  have hseg : q ∈ openSegment ℝ (q + t • d) (q + (-t) • d) := by
    refine ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have he := hq.2 (hmove t (abs_of_pos ht)) (hmove (-t) (by rw [abs_neg, abs_of_pos ht])) hseg
  exact hd ((smul_eq_zero.mp (add_eq_left.mp he)).resolve_left ht.ne')

private lemma Form.collinear_zeroSet {a : Form} {p : Plane} (hp : 0 < a.eval p) :
    Collinear ℝ {q | a.eval q = 0} := by
  rcases Set.eq_empty_or_nonempty {q | a.eval q = 0} with he | ⟨q, hq⟩
  · rw [he]
    exact collinear_empty ℝ Plane
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨q, (-(a.v : ℝ), (a.u : ℝ)), ?_⟩
  intro r hr
  change a.eval q = 0 at hq
  change a.eval r = 0 at hr
  have hlin : (a.u : ℝ) * (r.1 - q.1) + (a.v : ℝ) * (r.2 - q.2) = 0 := by
    unfold Form.eval at hq hr
    linear_combination hr - hq
  by_cases hu : (a.u : ℝ) = 0
  · have hv : (a.v : ℝ) ≠ 0 := by
      intro hv
      simp [Form.eval, hu, hv] at hp hq
      linarith
    refine ⟨(r.1 - q.1) / -(a.v : ℝ), Prod.ext ?_ ?_⟩
    · change r.1 = (r.1 - q.1) / -(a.v : ℝ) * -(a.v : ℝ) + q.1
      rw [div_mul_cancel₀ _ (neg_ne_zero.mpr hv)]
      ring
    · change r.2 = (r.1 - q.1) / -(a.v : ℝ) * (a.u : ℝ) + q.2
      have hz : (a.v : ℝ) * (r.2 - q.2) = 0 := by simpa [hu] using hlin
      rw [hu, mul_zero, zero_add, sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hv)]
  · refine ⟨(r.2 - q.2) / (a.u : ℝ), Prod.ext ?_ ?_⟩
    · change r.1 = (r.2 - q.2) / (a.u : ℝ) * -(a.v : ℝ) + q.1
      field_simp
      linear_combination hlin
    · change r.2 = (r.2 - q.2) / (a.u : ℝ) * (a.u : ℝ) + q.2
      rw [div_mul_cancel₀ _ hu]
      ring

/-- A supporting line can contain at most two extreme points. -/
private lemma extreme_on_line_encard {K : Set Plane} {a : Form} {p : Plane} (hp : 0 < a.eval p) :
    ((K.extremePoints ℝ) ∩ {q | a.eval q = 0}).encard ≤ 2 := by
  let E := K.extremePoints ℝ ∩ {q | a.eval q = 0}
  change E.encard ≤ 2
  by_cases h : E.encard ≤ 1
  · exact h.trans (by norm_num)
  obtain ⟨x, y, hx, hy, hxy⟩ := Set.one_lt_encard_iff.mp (lt_of_not_ge h)
  rw [← Set.encard_pair hxy]
  apply Set.encard_le_encard
  intro z hz
  by_contra hzne
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hzne
  obtain ⟨hzx, hzy⟩ := hzne
  have hsub : ({x, y, z} : Set Plane) ⊆ {q | a.eval q = 0} :=
    insert_subset_iff.mpr ⟨hx.2, insert_subset_iff.mpr ⟨hy.2, singleton_subset_iff.mpr hz.2⟩⟩
  have hcol := (a.collinear_zeroSet hp).subset hsub
  have no_middle {x y z : Plane} (hx : x ∈ K.extremePoints ℝ) (hy : y ∈ K.extremePoints ℝ)
      (hz : z ∈ K.extremePoints ℝ) (hxy : x ≠ y) (hyz : y ≠ z) (hb : Wbtw ℝ x y z) : False := by
    exact hxy (hy.2 hx.1 hz.1 (mem_openSegment_of_ne_left_right hxy hyz.symm hb.mem_segment))
  rcases hcol.wbtw_or_wbtw_or_wbtw with hb | hb | hb
  · exact no_middle hx.1 hy.1 hz.1 hxy (Ne.symm hzy) hb
  · exact no_middle hy.1 hz.1 hx.1 (Ne.symm hzy) hzx hb
  · exact no_middle hz.1 hx.1 hy.1 hzx hxy hb

/-- Count incidences between extreme points and bounding equations in both directions. -/
private lemma card_vertices_le (s : Finset Form) {p : Plane} (hp : p ∈ strictCell s) :
    ((weakCell s).extremePoints ℝ).Finite ∧ ((weakCell s).extremePoints ℝ).ncard ≤ s.card := by
  classical
  let E := (weakCell s).extremePoints ℝ
  let side (a : Form) := E ∩ {q | a.eval q = 0}
  have hside (a : Form) (ha : a ∈ s) : (side a).Finite ∧ (side a).ncard ≤ 2 :=
    (Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mp (extreme_on_line_encard (hp a ha))
  have hE : E.Finite := by
    refine (s.finite_toSet.biUnion (t := side) (fun a ha => (hside a ha).1)).subset ?_
    intro q hq
    obtain ⟨a, ha, _, _, _, hza, _⟩ := two_active hq
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, hq, hza⟩⟩
  let V := hE.toFinset
  have hrow (q : Plane) (hq : q ∈ V) : 2 ≤ (s.filter (fun a => a.eval q = 0)).card := by
    obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := two_active (hE.mem_toFinset.mp hq)
    have hsub : ({a, b} : Finset Form) ⊆ s.filter (fun a => a.eval q = 0) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha, hza⟩
      · exact Finset.mem_filter.mpr ⟨hb, hzb⟩
    simpa [Finset.card_pair hab] using Finset.card_le_card hsub
  have hcol (a : Form) (ha : a ∈ s) : (V.filter (fun q => a.eval q = 0)).card ≤ 2 := by
    have he : (↑(V.filter (fun q => a.eval q = 0)) : Set Plane) = side a := by
      ext q
      simp [V, side]
    rw [← Set.ncard_coe_finset, he]
    exact (hside a ha).2
  have hsum : 2 * V.card ≤ 2 * s.card := by
    calc
      2 * V.card = ∑ _q ∈ V, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ q ∈ V, (s.filter (fun a => a.eval q = 0)).card := Finset.sum_le_sum hrow
      _ = ∑ a ∈ s, (V.filter (fun q => a.eval q = 0)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _a ∈ s, (2 : ℕ) := Finset.sum_le_sum hcol
      _ = 2 * s.card := by simp [Nat.mul_comm]
  refine ⟨hE, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hE]
  change V.card ≤ s.card
  omega

/-- A compact convex planar cell with nonempty interior needs at least three extreme points. -/
private lemma card_vertices_ge (s : Finset Form) {p : Plane} (hp : p ∈ strictCell s)
    (hK : IsCompact (weakCell s)) (hE : ((weakCell s).extremePoints ℝ).Finite) :
    3 ≤ ((weakCell s).extremePoints ℝ).ncard := by
  classical
  let K := weakCell s
  let E := K.extremePoints ℝ
  -- The finite convex-hull argument is from mo-122908.lean by ChimdinduDenalexOrakwue.
  have hconv_eq : convexHull ℝ E = K := by
    have hcl := closure_convexHull_extremePoints hK (weakCell_convex s)
    have hcomp : IsCompact (convexHull ℝ E) := hE.isCompact_convexHull ℝ
    rw [hcomp.isClosed.closure_eq] at hcl
    exact hcl
  have hKint : p ∈ interior K := by
    refine mem_interior.mpr ⟨strictCell s, ?_, strictCell_open s, hp⟩
    exact fun q hq a ha => (hq a ha).le
  have hspan : affineSpan ℝ E = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior ⟨p, hconv_eq.symm ▸ hKint⟩
  have hdim : Module.finrank ℝ (vectorSpan ℝ E) = 2 := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top,
      finrank_top, Module.finrank_prod]
    simp
  let V := hE.toFinset
  have hV : (↑V : Set Plane) = E := hE.coe_toFinset
  have hpos : 0 < V.card := by
    obtain ⟨q, hq⟩ := hK.extremePoints_nonempty ⟨p, interior_subset hKint⟩
    exact Finset.card_pos.mpr ⟨q, hE.mem_toFinset.mpr hq⟩
  obtain ⟨k, hk⟩ : ∃ k, V.card = k + 1 := ⟨V.card - 1, by omega⟩
  have hrank : Module.finrank ℝ (vectorSpan ℝ (↑(V.image id) : Set Plane)) ≤ k :=
    finrank_vectorSpan_image_finset_le ℝ id V hk
  rw [Finset.image_id, hV, hdim] at hrank
  rw [Set.ncard_eq_toFinset_card _ hE]
  change 3 ≤ V.card
  omega

private lemma farey_face_vertices (m n : ℕ) (p : Plane) (hp : p ∈ faceRegion m n) :
    (extremePoints ℝ (closure (connectedComponentIn (faceRegion m n) p))).ncard = 3 ∨
    (extremePoints ℝ (closure (connectedComponentIn (faceRegion m n) p))).ncard = 4 := by
  let s := representatives p (candidates m n p)
  have hclosure : closure (connectedComponentIn (faceRegion m n) p) = weakCell s := by
    rw [component_eq_strictCell hp, closure_strictCell (p_mem_strictCell m n p),
      weakCell_eq_representatives hp]
  have hps : p ∈ strictCell s := fun a ha =>
    p_mem_strictCell m n p a (mem_representatives.mp ha).1
  have hK : IsCompact (weakCell s) := by
    have hsq : IsCompact square := isCompact_Icc.prod isCompact_Icc
    refine hsq.of_isClosed_subset (weakCell_closed s) ?_
    rw [← hclosure]
    refine closure_minimal (fun q hq => ?_) square_closed
    have hq' : q ∈ openSquare := (connectedComponentIn_subset _ _ hq : q ∈ faceRegion m n).1
    exact ⟨⟨hq'.1.1.le, hq'.1.2.le⟩, ⟨hq'.2.1.le, hq'.2.2.le⟩⟩
  rw [hclosure]
  obtain ⟨hE, hupper⟩ := card_vertices_le s hps
  have hle := hupper.trans (representatives_card hp)
  have hge := card_vertices_ge s hps hK hE
  omega

end OMA.FareyFaces

theorem OMA.solution : type_of% @OMA.S_mo_261530.main :=
  OMA.FareyFaces.farey_face_vertices
