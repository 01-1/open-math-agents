import OMAStatements.S_mo_416995

/-!
# Proof for mo-416995

Proves Frobenius's `p`-nilpotency criterion via downward fusion control on Sylow intersections,
the Focal Subgroup Theorem (`Subgroup.commutator_inf_eq_focalSubgroup`), and strong induction on
`Nat.card G`.
-/

universe u

namespace OMA.P_mo_416995

section

open Subgroup
open scoped commutatorElement Pointwise

lemma subgroup_card_lt_of_lt {G : Type u} [Group G] [Finite G] {A B : Subgroup G} (h : A < B) :
    Nat.card A < Nat.card B := by
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  obtain ⟨x, hxB, hxA⟩ := SetLike.exists_of_lt h
  refine Fintype.card_lt_of_injective_of_notMem (fun a : A => (⟨a.1, h.le a.2⟩ : B))
    (fun _ _ heq => Subtype.ext (congrArg (Subtype.val : B → G) heq)) (b := ⟨x, hxB⟩) ?_
  rintro ⟨a, ha⟩
  exact hxA ((by simpa using congrArg (Subtype.val : B → G) ha : (a : G) = x) ▸ a.2)

lemma isPGroup_subgroupOf {G : Type u} [Group G] {p : ℕ} {H : Subgroup G}
    (hH : IsPGroup p H) (K : Subgroup G) : IsPGroup p (H.subgroupOf K) := by
  intro x
  obtain ⟨k, hk⟩ := hH ⟨x.1, x.2⟩
  exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congr_arg Subtype.val hk))⟩

lemma isPGroup_quotient_of_subgroup {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hFrob : ∀ Q : Subgroup G, Q ≠ ⊥ → IsPGroup p Q →
      IsPGroup p (normalizer Q ⧸ (centralizer (Q : Set G)).subgroupOf (normalizer Q)))
    (M : Subgroup G) :
    ∀ Q₀ : Subgroup M, Q₀ ≠ ⊥ → IsPGroup p Q₀ →
      IsPGroup p (normalizer Q₀ ⧸ (centralizer (Q₀ : Set M)).subgroupOf (normalizer Q₀)) := by
  intro Q₀ hQ₀_ne hQ₀_p
  let Q : Subgroup G := Q₀.map M.subtype
  have hQ_ne : Q ≠ ⊥ := by
    intro hbot
    apply hQ₀_ne
    rw [eq_bot_iff]
    intro x hx
    have hxQ : (x : G) ∈ Q := mem_map_of_mem M.subtype hx
    rw [hbot, mem_bot] at hxQ
    exact Subtype.ext hxQ
  have hQ_p : IsPGroup p Q := hQ₀_p.map M.subtype
  have hQ_frob := hFrob Q hQ_ne hQ_p
  let C_G := (centralizer (Q : Set G)).subgroupOf (normalizer (Q : Set G))
  let C_M := (centralizer (Q₀ : Set M)).subgroupOf (normalizer (Q₀ : Set M))
  have h_norm_mem : ∀ x : normalizer (Q₀ : Set M), x.1.1 ∈ normalizer (Q : Set G) := by
    intro x g
    change g ∈ Q₀.map M.subtype ↔ x.1.1 * g * x.1.1⁻¹ ∈ Q₀.map M.subtype
    rw [mem_map, mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨x.1 * y * x.1⁻¹, (x.2 y).mp hy, rfl⟩
    · rintro ⟨y, hy, hy_eq⟩
      refine ⟨x.1⁻¹ * y * x.1, (x.2 (x.1⁻¹ * y * x.1)).mpr ?_, ?_⟩
      · have : x.1 * (x.1⁻¹ * y * x.1) * x.1⁻¹ = y := by group
        rwa [this]
      · have h_eq : x.1.1 * g * x.1.1⁻¹ = y.1 := hy_eq.symm
        calc
          ((x.1⁻¹ * y * x.1 : M) : G) = x.1.1⁻¹ * y.1 * x.1.1 := rfl
          _ = x.1.1⁻¹ * (x.1.1 * g * x.1.1⁻¹) * x.1.1 := by rw [h_eq]
          _ = g := by group
  let ι : normalizer (Q₀ : Set M) →* normalizer (Q : Set G) :=
    { toFun := fun x => ⟨x.1.1, h_norm_mem x⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  let φ : normalizer (Q₀ : Set M) →* normalizer (Q : Set G) ⧸ C_G :=
    (QuotientGroup.mk' C_G).comp ι
  have hker : φ.ker = C_M := by
    ext x
    simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, C_G, C_M, mem_subgroupOf, mem_centralizer_iff]
    constructor
    · intro h y hy
      exact Subtype.ext (h (y : G) (mem_map_of_mem M.subtype hy))
    · rintro h g ⟨y, hy, rfl⟩
      exact congr_arg Subtype.val (h y hy)
  have hinj : Function.Injective (QuotientGroup.kerLift φ) := QuotientGroup.kerLift_injective φ
  have hker_inj : Function.Injective
      ((QuotientGroup.kerLift φ).comp (QuotientGroup.quotientMulEquivOfEq hker).symm.toMonoidHom) :=
    hinj.comp (QuotientGroup.quotientMulEquivOfEq hker).symm.injective
  rw [IsPGroup.iff_orderOf] at hQ_frob ⊢
  intro q
  obtain ⟨k, hk⟩ := hQ_frob ((QuotientGroup.kerLift φ)
    ((QuotientGroup.quotientMulEquivOfEq hker).symm q))
  refine ⟨k, ?_⟩
  rwa [← orderOf_injective _ hker_inj q]

lemma normalizer_eq_sylow_mul_centralizer {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (Q : Subgroup G)
    (hQ : IsPGroup p (normalizer Q ⧸ (centralizer (Q : Set G)).subgroupOf (normalizer Q)))
    (R : Sylow p (normalizer Q)) {n : G} (hn : n ∈ normalizer Q) :
    ∃ r ∈ R.toSubgroup, ∃ c ∈ centralizer (Q : Set G), n = r.1 * c := by
  let C₀ := (centralizer (Q : Set G)).subgroupOf (normalizer Q)
  let π := QuotientGroup.mk' C₀
  let R_im : Subgroup (normalizer Q ⧸ C₀) := R.toSubgroup.map π
  have h_not_dvd : ¬ p ∣ R_im.index := by
    intro hdvd
    apply R.not_dvd_index
    have h1 : R_im.index = (R_im.comap π).index :=
      (Subgroup.index_comap_of_surjective R_im (QuotientGroup.mk'_surjective C₀)).symm
    have h2 : (R_im.comap π).index ∣ R.index :=
      Subgroup.index_dvd_of_le (Subgroup.le_comap_map π R.toSubgroup)
    exact hdvd.trans (h1 ▸ h2)
  have h_im_top : R_im = ⊤ := by
    rw [← Subgroup.index_eq_one]
    obtain ⟨k, hk⟩ := hQ.exists_card_eq
    have hdvd_pow : R_im.index ∣ p ^ k := hk ▸ R_im.index_dvd_card
    rcases (Nat.dvd_prime_pow Fact.out).mp hdvd_pow with ⟨m, _, hm⟩
    rcases eq_or_ne m 0 with rfl | hm_ne
    · simpa using hm
    · exact False.elim (h_not_dvd (hm ▸ dvd_pow_self p hm_ne))
  have h_mem : π ⟨n, hn⟩ ∈ R_im := h_im_top ▸ mem_top _
  rcases mem_map.mp h_mem with ⟨r, hrR, hr_eq⟩
  have h_ker : r⁻¹ * ⟨n, hn⟩ ∈ C₀ := by
    rw [← QuotientGroup.ker_mk' C₀, MonoidHom.mem_ker, map_mul, map_inv]
    change (π r)⁻¹ * π ⟨n, hn⟩ = 1
    rw [hr_eq, inv_mul_cancel]
  refine ⟨r, hrR, r.1⁻¹ * n, h_ker, by group⟩

lemma lt_inf_normalizer_of_lt {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {H D : Subgroup G} (hH : IsPGroup p H) (hD_lt : D < H) :
    D < H ⊓ normalizer D := by
  have h_nil : Group.IsNilpotent H := hH.isNilpotent
  have h_nc : NormalizerCondition H := @Group.normalizerCondition_of_isNilpotent H _ h_nil
  let D₀ : Subgroup H := D.subgroupOf H
  have hD₀_lt_top : D₀ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hD_lt.not_ge
    intro x hx
    have hxD₀ : (⟨x, hx⟩ : H) ∈ D₀ := htop ▸ mem_top _
    exact hxD₀
  obtain ⟨x, hx_norm, hx_not⟩ := SetLike.exists_of_lt (h_nc D₀ hD₀_lt_top)
  refine lt_of_le_of_ne (le_inf hD_lt.le (le_normalizer : D ≤ normalizer D)) ?_
  intro heq
  apply hx_not
  have hx_in : (x : G) ∈ H ⊓ normalizer D := by
    refine ⟨x.2, ?_⟩
    change (x : G) ∈ normalizer (D : Set G)
    rw [mem_normalizer_iff]
    intro g
    by_cases hgH : g ∈ H
    · have := (mem_normalizer_iff.mp hx_norm) ⟨g, hgH⟩
      simpa [D₀, mem_subgroupOf] using this
    · constructor
      · intro hgD; exact False.elim (hgH (hD_lt.le hgD))
      · intro hxgD
        have h1 : (x : G) * g * (x : G)⁻¹ ∈ H := hD_lt.le hxgD
        have h2 : (x : G)⁻¹ * ((x : G) * g * (x : G)⁻¹) * (x : G) ∈ H :=
          H.mul_mem (H.mul_mem (H.inv_mem x.2) h1) x.2
        have h3 : (x : G)⁻¹ * ((x : G) * g * (x : G)⁻¹) * (x : G) = g := by group
        exact False.elim (hgH (h3 ▸ h2))
  rw [← heq] at hx_in
  exact hx_in

lemma card_conj_smul {G : Type u} [Group G] (g : G) (H : Subgroup G) :
    Nat.card (MulAut.conj g • H : Subgroup G) = Nat.card H := by
  refine Nat.card_congr ?_
  refine
    { toFun := fun x => ⟨(MulAut.conj g)⁻¹ x.1,
        (Subgroup.mem_pointwise_smul_iff_inv_smul_mem).mp x.2⟩
      invFun := fun y => ⟨MulAut.conj g y.1,
        Subgroup.smul_mem_pointwise_smul y.1 (MulAut.conj g) H y.2⟩
      left_inv := fun x => Subtype.ext ((MulAut.conj g).apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext ((MulAut.conj g).symm_apply_apply y.1) }

lemma sylow_normalizer_map_eq {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (R : Sylow p (normalizer (P.toSubgroup : Set G)))
    (hPR : P.toSubgroup.subgroupOf (normalizer (P.toSubgroup : Set G)) ≤ R.toSubgroup) :
    R.toSubgroup.map (normalizer (P.toSubgroup : Set G)).subtype = P.toSubgroup := by
  have hP_le_R : P.toSubgroup ≤ R.toSubgroup.map (normalizer (P.toSubgroup : Set G)).subtype := by
    intro a ha
    have ha_sub : (⟨a, le_normalizer ha⟩ : normalizer (P.toSubgroup : Set G)) ∈ R.toSubgroup :=
      hPR ha
    exact Subgroup.mem_map_of_mem _ ha_sub
  have hR_p : IsPGroup p (R.toSubgroup.map (normalizer (P.toSubgroup : Set G)).subtype) :=
    R.2.map _
  have hR_card : Nat.card (R.toSubgroup.map (normalizer (P.toSubgroup : Set G)).subtype) ≤
      Nat.card P.toSubgroup := by
    have h_dvd : Nat.card (R.toSubgroup.map (normalizer (P.toSubgroup : Set G)).subtype) ∣
        Nat.card P.toSubgroup := by
      obtain ⟨Q, hRQ⟩ := hR_p.exists_le_sylow
      obtain ⟨u, huQ⟩ := MulAction.exists_smul_eq G Q P
      have h_le_Q := Subgroup.card_dvd_of_le hRQ
      have hQ_card : Nat.card Q.toSubgroup = Nat.card P.toSubgroup := by
        rw [← huQ, Sylow.coe_subgroup_smul, card_conj_smul]
      exact hQ_card ▸ h_le_Q
    exact Nat.le_of_dvd Nat.card_pos h_dvd
  exact (Subgroup.eq_of_le_of_card_ge hP_le_R hR_card).symm

lemma fusion_control_aux {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hFrob : ∀ Q : Subgroup G, Q ≠ ⊥ → IsPGroup p Q →
      IsPGroup p (normalizer Q ⧸ (centralizer (Q : Set G)).subgroupOf (normalizer Q)))
    (P : Sylow p G) :
    ∀ k : ℕ, ∀ (g : G),
      Nat.card ↥P.toSubgroup -
        Nat.card ↥(P.toSubgroup ⊓ (g⁻¹ • P : Sylow p G).toSubgroup) ≤ k →
      ∀ x ∈ P.toSubgroup, g * x * g⁻¹ ∈ P.toSubgroup →
      ∃ y ∈ P.toSubgroup, g * x * g⁻¹ = y * x * y⁻¹ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g hk x hxP hgxP
    by_cases hx1 : x = 1
    · refine ⟨1, P.one_mem, ?_⟩
      simp [hx1]
    let P2 : Sylow p G := g⁻¹ • P
    let D : Subgroup G := P.toSubgroup ⊓ P2.toSubgroup
    have hxP2 : x ∈ P2.toSubgroup := by
      change x ∈ (g⁻¹ • P : Sylow p G).toSubgroup
      rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simpa [MulAut.conj_apply] using hgxP
    have hxD : x ∈ D := ⟨hxP, hxP2⟩
    have hD_ne : D ≠ ⊥ := by
      intro hbot
      rw [hbot, mem_bot] at hxD
      exact hx1 hxD
    have hD_p : IsPGroup p D := P.2.to_le inf_le_left
    have hD_le_P : D ≤ P.toSubgroup := inf_le_left
    by_cases hDP : D = P.toSubgroup
    · have hP_le_P2 : P.toSubgroup ≤ P2.toSubgroup := hDP ▸ inf_le_right
      have h_card_eq : Nat.card P.toSubgroup = Nat.card P2.toSubgroup := by
        change Nat.card P.toSubgroup = Nat.card (g⁻¹ • P : Sylow p G).toSubgroup
        rw [Sylow.coe_subgroup_smul]
        exact (card_conj_smul g⁻¹ P.toSubgroup).symm
      have hP_eq_P2 : P.toSubgroup = P2.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge hP_le_P2 h_card_eq.ge
      have hg_norm : g ∈ normalizer P.toSubgroup := by
        have h_smul : g • P = P := by
          apply Sylow.ext
          have : g⁻¹ • P = P := Sylow.ext hP_eq_P2.symm
          calc
            (g • P : Sylow p G).toSubgroup = (g • (g⁻¹ • P) : Sylow p G).toSubgroup := by rw [this]
            _ = P.toSubgroup := by simp
        exact Sylow.smul_eq_iff_mem_normalizer.mp h_smul
      have hP_norm_p : IsPGroup p (P.toSubgroup.subgroupOf (normalizer P.toSubgroup)) :=
        isPGroup_subgroupOf P.2 _
      obtain ⟨R, hPR⟩ := hP_norm_p.exists_le_sylow
      have hR_le_P : R.toSubgroup.map (normalizer P.toSubgroup).subtype = P.toSubgroup :=
        sylow_normalizer_map_eq P R hPR
      have hP_ne : P.toSubgroup ≠ ⊥ := fun h => hD_ne (eq_bot_iff.mpr (h ▸ hD_le_P))
      obtain ⟨r, hrR, c, hcC, hgrc⟩ :=
        normalizer_eq_sylow_mul_centralizer P.toSubgroup (hFrob _ hP_ne P.2) R hg_norm
      have hrP : r.1 ∈ P.toSubgroup := by
        have h_map : r.1 ∈ R.toSubgroup.map (normalizer (P.toSubgroup : Set G)).subtype :=
          mem_map_of_mem _ hrR
        rwa [hR_le_P] at h_map
      have hcx : c * x * c⁻¹ = x := by
        have h_comm := mem_centralizer_iff.mp hcC x hxP
        rw [← h_comm, mul_inv_cancel_right]
      refine ⟨r.1, hrP, ?_⟩
      calc
        g * x * g⁻¹ = (r.1 * c) * x * (r.1 * c)⁻¹ := by rw [hgrc]
        _ = r.1 * (c * x * c⁻¹) * r.1⁻¹ := by group
        _ = r.1 * x * r.1⁻¹ := by rw [hcx]
    · have hD_lt_P : D < P.toSubgroup := lt_of_le_of_ne hD_le_P hDP
      have hP2_card : Nat.card P2.toSubgroup = Nat.card P.toSubgroup := by
        change Nat.card (g⁻¹ • P : Sylow p G).toSubgroup = Nat.card P.toSubgroup
        rw [Sylow.coe_subgroup_smul]
        exact card_conj_smul g⁻¹ P.toSubgroup
      have hD_lt_P2 : D < P2.toSubgroup := by
        refine lt_of_le_of_ne inf_le_right ?_
        intro h_eq
        have h_card_lt : Nat.card D < Nat.card P.toSubgroup := subgroup_card_lt_of_lt hD_lt_P
        rw [h_eq, hP2_card] at h_card_lt
        exact lt_irrefl _ h_card_lt
      have hN1_gt : D < P.toSubgroup ⊓ normalizer D :=
        lt_inf_normalizer_of_lt P.2 hD_lt_P
      have hN2_gt : D < P2.toSubgroup ⊓ normalizer D :=
        lt_inf_normalizer_of_lt P2.2 hD_lt_P2
      let N1 : Subgroup (normalizer (D : Set G)) :=
        (P.toSubgroup ⊓ normalizer (D : Set G)).subgroupOf (normalizer (D : Set G))
      have hN1_p : IsPGroup p N1 := isPGroup_subgroupOf (P.2.to_le inf_le_left) (normalizer D)
      obtain ⟨R, hN1R⟩ := hN1_p.exists_le_sylow
      let R_G : Subgroup G := R.toSubgroup.map (normalizer D).subtype
      have hR_G_p : IsPGroup p R_G := R.2.map _
      obtain ⟨P3, hR_P3⟩ := hR_G_p.exists_le_sylow
      have hN1_le_P3 : P.toSubgroup ⊓ normalizer D ≤ P3.toSubgroup := by
        intro a ha
        exact hR_P3 ⟨⟨a, ha.2⟩, hN1R ha, rfl⟩
      obtain ⟨u, huP3⟩ := MulAction.exists_smul_eq G P3 P
      have hu_inv : u⁻¹ • P = P3 := by
        rw [← huP3, inv_smul_smul]
      have h_card_u : Nat.card ↥(P.toSubgroup ⊓ (u⁻¹ • P).toSubgroup) > Nat.card D := by
        rw [hu_inv]
        exact lt_of_lt_of_le (subgroup_card_lt_of_lt hN1_gt)
          (Subgroup.card_le_of_le (le_inf inf_le_left hN1_le_P3))
      have h_k_u : Nat.card P.toSubgroup -
          Nat.card ↥(P.toSubgroup ⊓ (u⁻¹ • P).toSubgroup) < k := by
        have h_lt_sub : Nat.card P.toSubgroup -
            Nat.card ↥(P.toSubgroup ⊓ (u⁻¹ • P).toSubgroup) <
            Nat.card P.toSubgroup - Nat.card D :=
          Nat.sub_lt_sub_left (subgroup_card_lt_of_lt hD_lt_P) h_card_u
        exact lt_of_lt_of_le h_lt_sub hk
      have huxP : u * x * u⁻¹ ∈ P.toSubgroup := by
        rw [← huP3, Sylow.coe_subgroup_smul]
        simpa [MulAut.conj_apply] using Subgroup.smul_mem_pointwise_smul x (MulAut.conj u)
          P3.toSubgroup (hN1_le_P3 (hN1_gt.le hxD))
      obtain ⟨y1, hy1P, hy1_eq⟩ := ih _ h_k_u u le_rfl x hxP huxP
      let N2 : Subgroup (normalizer (D : Set G)) :=
        (P2.toSubgroup ⊓ normalizer (D : Set G)).subgroupOf (normalizer (D : Set G))
      have hN2_p : IsPGroup p N2 :=
        isPGroup_subgroupOf (P2.2.to_le inf_le_left) (normalizer (D : Set G))
      obtain ⟨R2, hN2R2⟩ := hN2_p.exists_le_sylow
      obtain ⟨n, hnR⟩ := MulAction.exists_smul_eq (normalizer (D : Set G)) R2 R
      obtain ⟨r, hrR, c, hcC, hnrc⟩ :=
        normalizer_eq_sylow_mul_centralizer D (hFrob D hD_ne hD_p) R n.2
      have hrP3 : (r : G) ∈ P3.toSubgroup := hR_P3 (mem_map_of_mem _ hrR)
      have hurP : u * (r : G) * u⁻¹ ∈ P.toSubgroup := by
        rw [← huP3, Sylow.coe_subgroup_smul]
        simpa [MulAut.conj_apply] using Subgroup.smul_mem_pointwise_smul (r : G)
          (MulAut.conj u) P3.toSubgroup hrP3
      have hcx : c * x * c⁻¹ = x := by
        have h_comm := mem_centralizer_iff.mp hcC x hxD
        rw [← h_comm, mul_inv_cancel_right]
      have hnx_eq : (n : G) * x * (n : G)⁻¹ = (r : G) * x * (r : G)⁻¹ := by
        calc
          (n : G) * x * (n : G)⁻¹ = ((r : G) * c) * x * ((r : G) * c)⁻¹ := by rw [hnrc]
          _ = (r : G) * (c * x * c⁻¹) * (r : G)⁻¹ := by group
          _ = (r : G) * x * (r : G)⁻¹ := by rw [hcx]
      let z : G := u * ((n : G) * x * (n : G)⁻¹) * u⁻¹
      have hz_conj : z = (u * (r : G) * u⁻¹) * (u * x * u⁻¹) * (u * (r : G) * u⁻¹)⁻¹ := by
        simp only [z, hnx_eq]
        group
      have hzP : z ∈ P.toSubgroup := by
        rw [hz_conj, hy1_eq]
        exact P.mul_mem (P.mul_mem hurP (P.mul_mem (P.mul_mem hy1P hxP) (P.inv_mem hy1P)))
          (P.inv_mem hurP)
      let w : G := g * (n : G)⁻¹ * u⁻¹
      have hwz_eq : w * z * w⁻¹ = g * x * g⁻¹ := by
        simp only [w, z]
        group
      have hwzP : w * z * w⁻¹ ∈ P.toSubgroup := hwz_eq ▸ hgxP
      have h_sub_w : MulAut.conj (n : G) • (P2.toSubgroup ⊓ normalizer D) ≤
          P3.toSubgroup ⊓ ((n : G) • P2).toSubgroup := by
        intro a ha
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at ha
        obtain ⟨haP2, haNorm⟩ := ha
        have haP2' : (n : G)⁻¹ * a * (n : G) ∈ P2.toSubgroup := by
          change _ ∈ P2
          simpa [MulAut.conj_apply] using haP2
        have haNorm' : (n : G)⁻¹ * a * (n : G) ∈ normalizer (D : Set G) := by
          simpa [MulAut.conj_apply] using haNorm
        have ha_in_norm : a ∈ normalizer (D : Set G) := by
          have h1 : (n : G) * ((n : G)⁻¹ * a * (n : G)) * (n : G)⁻¹ ∈ normalizer (D : Set G) :=
            (normalizer (D : Set G)).mul_mem ((normalizer (D : Set G)).mul_mem n.2 haNorm')
              ((normalizer (D : Set G)).inv_mem n.2)
          have h_eq : (n : G) * ((n : G)⁻¹ * a * (n : G)) * (n : G)⁻¹ = a := by group
          rwa [h_eq] at h1
        refine ⟨?_, ?_⟩
        · let a' : normalizer (D : Set G) := ⟨a, ha_in_norm⟩
          have hb_N2 : n⁻¹ * a' * n ∈ N2 := ⟨haP2', haNorm'⟩
          have ha_R2 : n⁻¹ * a' * n ∈ R2.toSubgroup := hN2R2 hb_N2
          have ha_R : a' ∈ R.toSubgroup := by
            rw [← hnR, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
            simpa [MulAut.conj_apply, a'] using ha_R2
          exact hR_P3 (mem_map_of_mem _ ha_R)
        · rw [Sylow.coe_subgroup_smul]
          have h_conj : MulAut.conj (n : G) ((n : G)⁻¹ * a * (n : G)) = a := by
            simp only [MulAut.conj_apply]
            group
          rw [← h_conj]
          exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj (n : G)) P2.toSubgroup haP2'
      have h_conj_u_eq : P.toSubgroup ⊓ (w⁻¹ • P).toSubgroup =
          MulAut.conj u • (P3.toSubgroup ⊓ ((n : G) • P2).toSubgroup) := by
        have hw_inv : w⁻¹ • P = u • ((n : G) • P2) := by
          have hw_eq : w⁻¹ = u * (n : G) * g⁻¹ := by simp [w, mul_assoc]
          rw [hw_eq, mul_smul, mul_smul]
        rw [hw_inv, ← huP3, Sylow.coe_subgroup_smul, Sylow.coe_subgroup_smul, smul_inf]
      have h_card_w : Nat.card ↥(P.toSubgroup ⊓ (w⁻¹ • P).toSubgroup) > Nat.card D := by
        rw [h_conj_u_eq, card_conj_smul]
        have h_card_n : Nat.card ↥(MulAut.conj (n : G) • (P2.toSubgroup ⊓ normalizer D)) =
            Nat.card ↥(P2.toSubgroup ⊓ normalizer D) :=
          card_conj_smul (n : G) _
        calc
          Nat.card D < Nat.card ↥(P2.toSubgroup ⊓ normalizer D) := subgroup_card_lt_of_lt hN2_gt
          _ = Nat.card ↥(MulAut.conj (n : G) • (P2.toSubgroup ⊓ normalizer D)) := h_card_n.symm
          _ ≤ Nat.card ↥(P3.toSubgroup ⊓ ((n : G) • P2).toSubgroup) :=
            Subgroup.card_le_of_le h_sub_w
      have h_k_w : Nat.card P.toSubgroup -
          Nat.card ↥(P.toSubgroup ⊓ (w⁻¹ • P).toSubgroup) < k := by
        have h_lt_sub : Nat.card P.toSubgroup -
            Nat.card ↥(P.toSubgroup ⊓ (w⁻¹ • P).toSubgroup) <
            Nat.card P.toSubgroup - Nat.card D :=
          Nat.sub_lt_sub_left (subgroup_card_lt_of_lt hD_lt_P) h_card_w
        exact lt_of_lt_of_le h_lt_sub hk
      obtain ⟨y2, hy2P, hy2_eq⟩ := ih _ h_k_w w le_rfl z hzP hwzP
      refine ⟨y2 * (u * (r : G) * u⁻¹) * y1,
        P.mul_mem (P.mul_mem hy2P hurP) hy1P, ?_⟩
      calc
        g * x * g⁻¹ = w * z * w⁻¹ := hwz_eq.symm
        _ = y2 * z * y2⁻¹ := hy2_eq
        _ = y2 * ((u * (r : G) * u⁻¹) * (u * x * u⁻¹) * (u * (r : G) * u⁻¹)⁻¹) * y2⁻¹ := by
          rw [hz_conj]
        _ = y2 * ((u * (r : G) * u⁻¹) * (y1 * x * y1⁻¹) * (u * (r : G) * u⁻¹)⁻¹) * y2⁻¹ := by
          rw [hy1_eq]
        _ = (y2 * (u * (r : G) * u⁻¹) * y1) * x * (y2 * (u * (r : G) * u⁻¹) * y1)⁻¹ := by
          group

lemma fusion_control {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hFrob : ∀ Q : Subgroup G, Q ≠ ⊥ → IsPGroup p Q →
      IsPGroup p (normalizer Q ⧸ (centralizer (Q : Set G)).subgroupOf (normalizer Q)))
    (P : Sylow p G) (g : G) {x : G} (hxP : x ∈ P.toSubgroup)
    (hgxP : g * x * g⁻¹ ∈ P.toSubgroup) :
    ∃ y ∈ P.toSubgroup, g * x * g⁻¹ = y * x * y⁻¹ :=
  fusion_control_aux hFrob P (Nat.card P.toSubgroup) g (Nat.sub_le _ _) x hxP hgxP

lemma frobenius_ind :
    ∀ n : ℕ, ∀ {G : Type u} [Group G] [Finite G], Nat.card G = n →
      ∀ {p : ℕ} [Fact p.Prime],
        (∀ Q : Subgroup G, Q ≠ ⊥ → IsPGroup p Q →
          IsPGroup p (normalizer Q ⧸ (centralizer (Q : Set G)).subgroupOf (normalizer Q))) →
        ∀ P : Sylow p G, ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' P := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hn p _ hFrob P
    by_cases hP_bot : P.toSubgroup = ⊥
    · have h_comp : (⊤ : Subgroup G).IsComplement' P := by
        rw [show (P : Subgroup G) = ⊥ from hP_bot]
        exact isComplement'_top_bot
      exact ⟨⊤, inferInstance, h_comp⟩
    have h_foc_le : P.focalSubgroup ≤ (_root_.commutator P.toSubgroup).map P.toSubgroup.subtype := by
      rw [focalSubgroup_def, closure_le]
      rintro g ⟨hgP, x, hxP, u, rfl⟩
      have hux : u * x⁻¹ * u⁻¹ ∈ P.toSubgroup := by
        have h1 : x⁻¹ * ⁅x, u⁆ ∈ P.toSubgroup := P.mul_mem (P.inv_mem hxP) hgP
        convert h1 using 1
        rw [commutatorElement_def]
        group
      obtain ⟨y, hyP, hy_eq⟩ := fusion_control hFrob P u (P.inv_mem hxP) hux
      have h_eq : ⁅x, u⁆ = ⁅x, y⁆ := by
        calc
          ⁅x, u⁆ = x * (u * x⁻¹ * u⁻¹) := by rw [commutatorElement_def]; group
          _ = x * (y * x⁻¹ * y⁻¹) := by rw [hy_eq]
          _ = ⁅x, y⁆ := by rw [commutatorElement_def]; group
      rw [h_eq]
      exact ⟨⁅(⟨x, hxP⟩ : P.toSubgroup), (⟨y, hyP⟩ : P.toSubgroup)⁆,
        commutator_mem_commutator (mem_top _) (mem_top _), rfl⟩
    have hP_nontriv : Nontrivial P.toSubgroup := by
      rw [nontrivial_iff]
      by_contra h
      push Not at h
      apply hP_bot
      rw [eq_bot_iff]
      intro x hx
      exact congr_arg Subtype.val (h ⟨x, hx⟩ 1)
    have hP_nil : Group.IsNilpotent P.toSubgroup := P.2.isNilpotent
    have hP_solv : Group.IsSolvable P.toSubgroup := inferInstance
    have h_comm_lt : _root_.commutator P.toSubgroup < ⊤ :=
      @Group.IsSolvable.commutator_lt_top_of_nontrivial P.toSubgroup _ hP_solv hP_nontriv
    have h_foc_lt : P.focalSubgroup < P.toSubgroup := by
      refine lt_of_le_of_lt h_foc_le (lt_of_le_of_ne (Subgroup.map_subtype_le _) ?_)
      intro heq
      obtain ⟨x, -, hx_not⟩ := SetLike.exists_of_lt h_comm_lt
      have hx_in : (x : G) ∈ (_root_.commutator P.toSubgroup).map P.toSubgroup.subtype :=
        heq.symm ▸ x.2
      rcases hx_in with ⟨y, hy, hy_eq⟩
      exact hx_not ((Subtype.ext hy_eq) ▸ hy)
    let M : Subgroup G := P.transferFocal.ker
    have hM_norm : M.Normal := P.transferFocal.normal_ker
    have hM_inf : M ⊓ P.toSubgroup = P.focalSubgroup :=
      Subgroup.ker_transferFocal_inf_eq_focalSubgroup P
    have hM_lt_top : M < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro hM_top
      have h_eq : P.focalSubgroup = P.toSubgroup := by
        rw [← hM_inf, hM_top, top_inf_eq]
      exact h_foc_lt.ne h_eq
    have hM_card_lt : Nat.card M < n := by
      have h_lt := subgroup_card_lt_of_lt hM_lt_top
      rw [Subgroup.card_top] at h_lt
      rwa [← hn]
    let P_M : Sylow p M := default
    obtain ⟨K₀, hK₀_norm, hK₀_comp⟩ :=
      ih (Nat.card M) hM_card_lt rfl (isPGroup_quotient_of_subgroup hFrob M) P_M
    have hK₀_coprime : Nat.Coprime p (Nat.card K₀) := by
      rw [Nat.Prime.coprime_iff_not_dvd Fact.out, ← hK₀_comp.index_eq_card]
      exact P_M.not_dvd_index
    have h_quot_p : IsPGroup p (M ⧸ K₀) := by
      obtain ⟨k, hk⟩ := P_M.2.exists_card_eq
      apply IsPGroup.of_card
      have h_card_quot : Nat.card (M ⧸ K₀) = K₀.index := K₀.index_eq_card.symm
      have h_idx_eq : K₀.index = Nat.card P_M := by
        have h_mul := hK₀_comp.card_mul_card
        have h_mul2 := K₀.index_mul_card
        have hK₀_pos : 0 < Nat.card K₀ := Nat.card_pos
        nlinarith
      rw [h_card_quot, h_idx_eq, hk]
    have hK₀_char : ∀ x (hxM : x ∈ M), (⟨x, hxM⟩ : M) ∈ K₀ ↔ Nat.Coprime p (orderOf x) := by
      intro x hxM
      have h_ord_eq : orderOf (⟨x, hxM⟩ : M) = orderOf x := Subgroup.orderOf_mk x hxM
      constructor
      · intro hxK₀
        have : Fintype K₀ := Fintype.ofFinite K₀
        have hdvd : orderOf (⟨⟨x, hxM⟩, hxK₀⟩ : K₀) ∣ Nat.card K₀ := by
          rw [Nat.card_eq_fintype_card]
          exact orderOf_dvd_card
        have h_ord2 : orderOf (⟨⟨x, hxM⟩, hxK₀⟩ : K₀) = orderOf (⟨x, hxM⟩ : M) :=
          Subgroup.orderOf_mk (⟨x, hxM⟩ : M) hxK₀
        rw [h_ord2, h_ord_eq] at hdvd
        exact hK₀_coprime.coprime_dvd_right hdvd
      · intro hcop
        let π := QuotientGroup.mk' K₀
        have h_ord_im1 : orderOf (π ⟨x, hxM⟩) ∣ orderOf x := by
          rw [← h_ord_eq]
          exact orderOf_map_dvd π ⟨x, hxM⟩
        obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp h_quot_p (π ⟨x, hxM⟩)
        have h_cop_im : Nat.Coprime (orderOf (π ⟨x, hxM⟩)) (p ^ k) :=
          (hcop.coprime_dvd_right h_ord_im1).symm.pow_right k
        rw [← hk] at h_cop_im
        have h_ord_one : orderOf (π ⟨x, hxM⟩) = 1 := by simpa using h_cop_im
        have : π ⟨x, hxM⟩ = 1 := orderOf_eq_one_iff.mp h_ord_one
        rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
    let K : Subgroup G := K₀.map M.subtype
    have hK_norm : K.Normal := by
      constructor
      intro x hxK g
      rcases hxK with ⟨x₀, hx₀K₀, rfl⟩
      have hx₀_cop : Nat.Coprime p (orderOf (x₀ : G)) :=
        (hK₀_char x₀.1 x₀.2).mp hx₀K₀
      have hgxM : g * x₀.1 * g⁻¹ ∈ M := hM_norm.conj_mem x₀.1 x₀.2 g
      have h_ord_conj : orderOf (g * x₀.1 * g⁻¹) = orderOf (x₀ : G) :=
        (MulAut.conj g).orderOf_eq x₀.1
      have h_in_K₀ : (⟨g * x₀.1 * g⁻¹, hgxM⟩ : M) ∈ K₀ :=
        (hK₀_char _ hgxM).mpr (h_ord_conj ▸ hx₀_cop)
      exact mem_map_of_mem M.subtype h_in_K₀
    have hK_card : Nat.card K = Nat.card K₀ := Subgroup.card_map_of_injective M.subtype_injective
    have h_disj : Disjoint K P.toSubgroup := by
      rw [disjoint_iff]
      apply Subgroup.card_eq_one.mp
      have hdvdK : Nat.card (K ⊓ P.toSubgroup : Subgroup G) ∣ Nat.card K :=
        Subgroup.card_dvd_of_le inf_le_left
      have hdvdP : Nat.card (K ⊓ P.toSubgroup : Subgroup G) ∣ Nat.card P.toSubgroup :=
        Subgroup.card_dvd_of_le inf_le_right
      obtain ⟨k, hk⟩ := P.2.exists_card_eq
      rw [hk] at hdvdP
      have hcop : Nat.Coprime (p ^ k) (Nat.card K) :=
        ((hK_card ▸ hK₀_coprime).pow_left k)
      exact Nat.eq_one_of_dvd_coprimes hcop hdvdP hdvdK
    have h_mul_card : Nat.card K * Nat.card P.toSubgroup = Nat.card G := by
      have hGM : Nat.card G = M.index * Nat.card M := M.index_mul_card.symm
      have hMP : Nat.card M = Nat.card K₀ * Nat.card P_M := hK₀_comp.card_mul_card.symm
      have hGP : Nat.card G = P.index * Nat.card P.toSubgroup := P.index_mul_card.symm
      have hM_idx_p : ∃ a : ℕ, M.index = p ^ a := by
        have heq : M.index = Nat.card (G ⧸ M) := Subgroup.index_eq_card M
        have h_iso : G ⧸ M ≃* P ⧸ P.focalSubgroupOf :=
          transferFocal.quotientKerMulEquivQuotientFocalSubroupOf P
        have h_card_eq : Nat.card (G ⧸ M) = Nat.card (P ⧸ P.focalSubgroupOf) :=
          Nat.card_congr h_iso.toEquiv
        rw [heq, h_card_eq]
        exact (P.2.to_quotient P.focalSubgroupOf).exists_card_eq
      obtain ⟨a, ha⟩ := hM_idx_p
      obtain ⟨b, hb⟩ := P_M.2.exists_card_eq
      obtain ⟨c, hc⟩ := P.2.exists_card_eq
      have h_eq1 : Nat.card G = Nat.card K * p ^ (a + b) := by
        rw [hGM, hMP, ha, hb, hK_card, pow_add]
        ring
      have h_eq2 : Nat.card G = P.index * p ^ c := by rw [hGP, hc]
      have h_cop_K : Nat.Coprime (Nat.card K) (p ^ c) :=
        (hK_card ▸ hK₀_coprime).symm.pow_right c
      have h_cop_P : Nat.Coprime P.index (p ^ (a + b)) :=
        ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr P.not_dvd_index).symm.pow_right (a + b)
      have hK_dvd : Nat.card K ∣ P.index := by
        have h1 : Nat.card K ∣ P.index * p ^ c := h_eq2 ▸ (h_eq1 ▸ dvd_mul_right _ _)
        exact h_cop_K.dvd_of_dvd_mul_right h1
      have hP_dvd : P.index ∣ Nat.card K := by
        have h1 : P.index ∣ Nat.card K * p ^ (a + b) := h_eq1 ▸ (h_eq2 ▸ dvd_mul_right _ _)
        exact h_cop_P.dvd_of_dvd_mul_right h1
      have hK_eq_P : Nat.card K = P.index := Nat.dvd_antisymm hK_dvd hP_dvd
      rw [hK_eq_P, hGP]
    exact ⟨K, hK_norm, isComplement'_of_card_mul_and_disjoint h_mul_card h_disj⟩

end

end OMA.P_mo_416995

section

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_416995.main := by
  intro G _ _ p _
  constructor
  · rintro ⟨K, hK_norm, hK_cop, n, hn_idx⟩ H hH_p hH_ne
    have hKH : K ⊓ H = ⊥ := by
      apply Subgroup.card_eq_one.mp
      obtain ⟨k, hk⟩ := hH_p.exists_card_eq
      have hdvdK : Nat.card ↥(K ⊓ H) ∣ Nat.card K := Subgroup.card_dvd_of_le inf_le_left
      have hdvdH : Nat.card ↥(K ⊓ H) ∣ p ^ k := hk ▸ Subgroup.card_dvd_of_le inf_le_right
      exact Nat.eq_one_of_dvd_coprimes (hK_cop.pow_right k) hdvdK hdvdH
    let N := normalizer (H : Set G)
    let K₀ := K.subgroupOf N
    let C₀ := (centralizer (H : Set G)).subgroupOf N
    have hK₀_norm : K₀.Normal := inferInstance
    have hK₀_le_C₀ : K₀ ≤ C₀ := by
      intro x hxK₀ y hyH
      have h_comm_K : (x : G) * (y * (x : G)⁻¹ * y⁻¹) ∈ K :=
        K.mul_mem hxK₀ (hK_norm.conj_mem (x : G)⁻¹ (K.inv_mem hxK₀) y)
      have h_comm_H : (x : G) * y * (x : G)⁻¹ * y⁻¹ ∈ H :=
        H.mul_mem ((x.2 y).mp hyH) (H.inv_mem hyH)
      have h_assoc : (x : G) * (y * (x : G)⁻¹ * y⁻¹) = (x : G) * y * (x : G)⁻¹ * y⁻¹ := by group
      have h_in : (x : G) * y * (x : G)⁻¹ * y⁻¹ ∈ K ⊓ H := ⟨h_assoc ▸ h_comm_K, h_comm_H⟩
      rw [hKH, mem_bot] at h_in
      calc
        y * (x : G) = ((x : G) * y * (x : G)⁻¹ * y⁻¹)⁻¹ * ((x : G) * y) := by group
        _ = 1⁻¹ * ((x : G) * y) := by rw [h_in]
        _ = (x : G) * y := by simp
    have hGK_p : IsPGroup p (G ⧸ K) :=
      IsPGroup.of_card (by rw [← Subgroup.index_eq_card K, hn_idx])
    let ψ : N →* G ⧸ K := (QuotientGroup.mk' K).comp N.subtype
    have hker : ψ.ker = K₀ := by
      ext x
      simp [ψ, K₀, QuotientGroup.eq_one_iff, mem_subgroupOf]
    have hinj : Function.Injective ((QuotientGroup.kerLift ψ).comp
        (QuotientGroup.quotientMulEquivOfEq hker).symm.toMonoidHom) :=
      (QuotientGroup.kerLift_injective ψ).comp
        (QuotientGroup.quotientMulEquivOfEq hker).symm.injective
    have hNK₀_p : IsPGroup p (N ⧸ K₀) := by
      rw [IsPGroup.iff_orderOf]
      intro q
      obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hGK_p) _
      exact ⟨k, by rwa [← orderOf_injective _ hinj q]⟩
    let π : N ⧸ K₀ →* N ⧸ C₀ :=
      QuotientGroup.lift K₀ (QuotientGroup.mk' C₀) fun x hx => by
        rw [QuotientGroup.ker_mk']
        exact hK₀_le_C₀ hx
    have hπ_surj : Function.Surjective π := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C₀ q
      exact ⟨QuotientGroup.mk' K₀ x, rfl⟩
    rw [IsPGroup.iff_orderOf] at hNK₀_p ⊢
    intro q
    obtain ⟨q₀, rfl⟩ := hπ_surj q
    obtain ⟨k, hk⟩ := hNK₀_p q₀
    have hdvd := orderOf_map_dvd π q₀
    rw [hk] at hdvd
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd
    exact ⟨m, hm⟩
  · intro hFrob
    have hFrob' : ∀ Q : Subgroup G, Q ≠ ⊥ → IsPGroup p Q →
        IsPGroup p (normalizer Q ⧸ (centralizer (Q : Set G)).subgroupOf (normalizer Q)) :=
      fun Q hQ_ne hQ_p => hFrob Q hQ_p hQ_ne
    let P : Sylow p G := default
    obtain ⟨K, hK_norm, hKP⟩ := OMA.P_mo_416995.frobenius_ind (Nat.card G) rfl hFrob' P
    refine ⟨K, hK_norm, ?_, ?_⟩
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Fact.out, ← hKP.index_eq_card]
      exact P.not_dvd_index
    · obtain ⟨k, hk⟩ := P.2.exists_card_eq
      refine ⟨k, ?_⟩
      have h_mul := hKP.card_mul_card
      have h_mul2 := K.index_mul_card
      have hK_pos : 0 < Nat.card K := Nat.card_pos
      have h_eq : K.index * Nat.card K = Nat.card P.toSubgroup * Nat.card K := by
        rw [h_mul2, ← h_mul, mul_comm]
      exact (Nat.mul_right_cancel hK_pos h_eq).trans hk

end
