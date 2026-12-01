import OMAStatements.S_mo_285694

/-!
Proof of MathOverflow 285694:
Number of unrestricted C-edge-colorings of an unlabeled complete graph K_n,
via Burnside's lemma and cycle-orbit decomposition of unordered pairs.

Original formal proof by Ben McIlwain (CydeWeys), using Antigravity/Gemini,
PR #170286. This version replaces the explicit construction of cycle coordinates
with Mathlib's equivariant identification of an orbit with a cyclic group, and
uses the cyclic subgroup's fixed-point theorem to descend colorings to its orbits.
Nontrivial cycles are counted directly through their supports. Simultaneous
coordinate shifts follow from the generalized Chinese remainder theorem.
-/

namespace OMA.P_mo_285694

open OMA.S_mo_285694
open Classical

private instance edgeMulAction (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Edge n) where
  smul := edgeAct
  one_smul e := by
    apply Subtype.ext
    change Sym2.map (⇑(1 : Equiv.Perm (Fin n))) e.1 = e.1
    simp
  mul_smul σ τ e := by
    apply Subtype.ext
    change Sym2.map (⇑(σ * τ)) e.1 = Sym2.map (⇑σ) (Sym2.map (⇑τ) e.1)
    simp [Equiv.Perm.coe_mul, Sym2.map_map]

private lemma cyclic_orbit_iff {G X : Type*} [Group G] [MulAction G X] (g : G) (x y : X) :
    MulAction.orbitRel (Subgroup.zpowers g) X x y ↔ ∃ k : ℤ, (g ^ k) • x = y := by
  let R := MulAction.orbitRel (Subgroup.zpowers g) X
  constructor
  · intro h
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := R.symm h
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact R.symm ⟨⟨_, k, rfl⟩, hk⟩

private lemma orbitRel_edge_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (e₁ e₂ : Edge n) :
    MulAction.orbitRel (Subgroup.zpowers σ) (Edge n) e₁ e₂ ↔
      ∃ k : ℤ, edgeAct (σ ^ k) e₁ = e₂ :=
  cyclic_orbit_iff σ e₁ e₂

private lemma card_fixedBy_coloring (n C : ℕ) (σ : Equiv.Perm (Fin n)) :
    Fintype.card (MulAction.fixedBy (Edge n → Fin C) σ) =
      C ^ Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n))) := by
  classical
  let G := Subgroup.zpowers σ
  have invariant (f : MulAction.fixedBy (Edge n → Fin C) σ) (g : G) (e : Edge n) :
      f.1 (g • e) = f.1 e := by
    obtain ⟨j, hj⟩ := g.property
    have hg : f.1 ∈ MulAction.fixedBy (Edge n → Fin C) g.val := by
      rw [← hj]
      exact MulAction.mem_fixedBy_zpow f.property j
    have h := congrFun hg (g.val • e)
    change f.1 (g.val⁻¹ • g.val • e) = f.1 (g.val • e) at h
    change f.1 (g.val • e) = f.1 e
    simpa using h.symm
  let equiv : MulAction.fixedBy (Edge n → Fin C) σ ≃
      (Quotient (MulAction.orbitRel G (Edge n)) → Fin C) :=
    { toFun := fun f => Quotient.lift f.val (by
        rintro a b ⟨g, rfl⟩
        exact invariant f g b)
      invFun := fun h => ⟨fun e => h ⟦e⟧, by
        funext e
        change h ⟦σ⁻¹ • e⟧ = h ⟦e⟧
        exact congrArg h (Quotient.sound ⟨⟨σ⁻¹, G.inv_mem (Subgroup.mem_zpowers σ)⟩, rfl⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => funext fun q => Quotient.inductionOn q fun _ => rfl }
  rw [Fintype.card_congr equiv, Fintype.card_fun, Fintype.card_fin]

private abbrev VertOrb {n : ℕ} (σ : Equiv.Perm (Fin n)) : Type :=
  Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n))

private noncomputable def orbLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : VertOrb σ) : ℕ :=
  Fintype.card {x : Fin n // (⟦x⟧ : VertOrb σ) = o}

private lemma orbitRel_fin_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    MulAction.orbitRel (Subgroup.zpowers σ) (Fin n) x y ↔ σ.SameCycle x y := by
  exact cyclic_orbit_iff σ x y

private lemma orbLen_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : VertOrb σ) :
    0 < orbLen σ o := by
  have : Nonempty {x : Fin n // (⟦x⟧ : VertOrb σ) = o} := ⟨⟨Quotient.out o, Quotient.out_eq o⟩⟩
  exact Fintype.card_pos

private lemma orbLen_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : VertOrb σ) :
    orbLen σ o ≤ n := by
  simpa [orbLen] using Fintype.card_subtype_le (fun x : Fin n => (⟦x⟧ : VertOrb σ) = o)

private lemma orbLen_eq_one_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    orbLen σ (⟦x⟧ : VertOrb σ) = 1 ↔ σ x = x := by
  constructor
  · intro h
    have hsub : Subsingleton {y : Fin n // (⟦y⟧ : VertOrb σ) = ⟦x⟧} :=
      Fintype.card_le_one_iff_subsingleton.mp (by simpa [orbLen] using h.le)
    have hx : (⟦σ x⟧ : VertOrb σ) = ⟦x⟧ :=
      (Quotient.sound ((orbitRel_fin_iff σ x (σ x)).mpr ⟨1, by simp⟩)).symm
    have heq : (⟨σ x, hx⟩ : {y : Fin n // (⟦y⟧ : VertOrb σ) = ⟦x⟧}) = ⟨x, rfl⟩ :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val heq
  · intro hfix
    have heq : ∀ y : {y : Fin n // (⟦y⟧ : VertOrb σ) = ⟦x⟧}, y = ⟨x, rfl⟩ :=
      fun y => Subtype.ext (((orbitRel_fin_iff σ y.1 x).mp (Quotient.exact y.2)).eq_of_right hfix)
    rw [orbLen]
    convert Fintype.card_eq_one_iff.mpr ⟨⟨x, rfl⟩, heq⟩

private lemma mem_orbit_iff_mem_cycleOf_support {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Fin n) (hx : σ x ≠ x) (y : Fin n) :
    (⟦y⟧ : VertOrb σ) = ⟦x⟧ ↔ y ∈ (σ.cycleOf x).support := by
  rw [Equiv.Perm.mem_support_cycleOf_iff]
  constructor
  · intro hy
    exact ⟨(orbitRel_fin_iff σ x y).mp (Quotient.exact hy.symm), Equiv.Perm.mem_support.mpr hx⟩
  · rintro ⟨hsc, _⟩
    exact Quotient.sound ((orbitRel_fin_iff σ y x).mpr hsc.symm)

private lemma orbLen_count {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = k)).card =
      if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k := by
  classical
  split_ifs with hk1
  · subst k
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    exact
      { toFun := fun o => ⟨o.1.out, (orbLen_eq_one_iff σ _).mp (by rw [Quotient.out_eq]; exact o.2)⟩
        invFun := fun x => ⟨⟦x.val⟧, (orbLen_eq_one_iff σ _).mpr x.2⟩
        left_inv := fun o => Subtype.ext (Quotient.out_eq o.1)
        right_inv := fun x => Subtype.ext (((orbitRel_fin_iff σ _ x.val).mp
          (Quotient.exact (Quotient.out_eq (⟦x.val⟧ : VertOrb σ)))).eq_of_right x.2) }
  · have moved (o : VertOrb σ) (h : orbLen σ o = k) : o.out ∈ σ.support := by
      apply Equiv.Perm.mem_support.mpr
      intro hx
      have h1 := (orbLen_eq_one_iff σ o.out).mpr hx
      rw [Quotient.out_eq, h] at h1
      exact hk1 h1
    have length_eq {x : Fin n} (hx : x ∈ σ.support) :
        orbLen σ ⟦x⟧ = (σ.cycleOf x).support.card := by
      rw [orbLen, Fintype.card_subtype]
      congr 1
      ext y
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
        mem_orbit_iff_mem_cycleOf_support σ x (Equiv.Perm.mem_support.mp hx) y
    have cycle_eq (o : VertOrb σ) (x : Fin n) (hx : (⟦x⟧ : VertOrb σ) = o) :
        σ.cycleOf o.out = σ.cycleOf x :=
      ((orbitRel_fin_iff σ _ _).mp (Quotient.exact ((Quotient.out_eq o).trans hx.symm))).cycleOf_eq
    rw [Equiv.Perm.cycleType_def, Multiset.count_map]
    change _ = (σ.cycleFactorsFinset.filter (fun p => k = p.support.card)).card
    apply Finset.card_bij (fun o _ => σ.cycleOf o.out)
    · intro o ho
      have h := (Finset.mem_filter.mp ho).2
      have hm := moved o h
      exact Finset.mem_filter.mpr ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hm,
        by simpa only [Quotient.out_eq, h] using length_eq hm⟩
    · intro a ha b hb heq
      have hsc := (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
        (moved a (Finset.mem_filter.mp ha).2) (moved b (Finset.mem_filter.mp hb).2)).mpr heq
      simpa only [Quotient.out_eq] using Quotient.sound ((orbitRel_fin_iff σ _ _).mpr hsc)
    · intro p hp
      obtain ⟨hp, hcard⟩ := Finset.mem_filter.mp hp
      obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp).1.nonempty_support
      have heq := (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ p hp x).mpr hx
      refine ⟨⟦x⟧, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (cycle_eq _ x rfl).trans heq.symm⟩
      rw [length_eq (Equiv.Perm.mem_cycleFactorsFinset_support_le hp hx), ← heq, ← hcard]

private lemma orb_equiv_zmod {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : VertOrb σ) :
    ∃ e : ZMod (orbLen σ o) ≃ {x : Fin n // (⟦x⟧ : VertOrb σ) = o},
      ∀ (a : ZMod (orbLen σ o)) (k : ℤ), (e (a + (k : ZMod (orbLen σ o)))).1 = (σ ^ k) (e a).1 := by
  classical
  let x := Quotient.out o
  let G := Subgroup.zpowers σ
  let e : MulAction.orbit G x ≃ {y : Fin n // (⟦y⟧ : VertOrb σ) = o} :=
    Equiv.subtypeEquivRight fun y => by
      change MulAction.orbitRel G (Fin n) y x ↔ _
      rw [← Quotient.eq, Quotient.out_eq]
  have h : orbLen σ o = Function.minimalPeriod (σ • ·) x := by
    rw [MulAction.minimalPeriod_eq_card, orbLen]
    exact Fintype.card_congr e.symm
  rw [h]
  refine ⟨(MulAction.orbitZPowersEquiv σ x).symm.trans e, ?_⟩
  intro a k
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
  rw [← Int.cast_add]
  simp only [Equiv.trans_apply, MulAction.orbitZPowersEquiv_symm_apply']
  change (σ ^ (j + k)) x = (σ ^ k) ((σ ^ j) x)
  rw [add_comm, zpow_add, Equiv.Perm.mul_apply]

private noncomputable def edgeProj {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    Sym2 (VertOrb σ) :=
  Sym2.map (Quotient.mk _) e.1

private lemma edgeProj_zpow {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℤ) (e : Edge n) :
    edgeProj σ (edgeAct (σ ^ k) e) = edgeProj σ e := by
  simp only [edgeProj, edgeAct, Sym2.map_map]
  congr 1
  ext x
  exact Quotient.sound ((orbitRel_fin_iff σ _ _).mpr ⟨-k, by simp⟩)

private lemma card_diag_fiber {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : VertOrb σ) :
    let fib := {e : Edge n // edgeProj σ e = s(o, o)}
    let act : MulAction (Subgroup.zpowers σ) fib :=
      { smul := fun g e => ⟨edgeAct g.1 e.1, by
          rcases g.2 with ⟨k, hk⟩
          rw [← hk, edgeProj_zpow, e.2]⟩
        one_smul := fun e => Subtype.ext (one_smul (Equiv.Perm (Fin n)) e.1)
        mul_smul := fun g h e => Subtype.ext (mul_smul g.1 h.1 e.1) }
    @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act))
      (Fintype.ofFinite _) = orbLen σ o / 2 := by
  classical
  intro fib act
  let : MulAction (Subgroup.zpowers σ) fib := act
  let l := orbLen σ o
  have hl_pos : 0 < l := orbLen_pos σ o
  have : NeZero l := ⟨hl_pos.ne'⟩
  rcases orb_equiv_zmod σ o with ⟨eo, heo⟩
  let D := Finset.Icc 1 (l / 2)
  have hD_card : Fintype.card D = l / 2 := by
    rw [Fintype.card_coe, Nat.card_Icc]
    omega
  have hneg_sum : ∀ x : ZMod l, x ≠ 0 → x.val + (-x).val = l := by
    intro x hx
    have : NeZero x := ⟨hx⟩
    rw [ZMod.val_neg_of_ne_zero]
    exact Nat.add_sub_of_le (ZMod.val_lt x).le
  have hl2 : fib → 2 ≤ l := fun e => by
    rcases e with ⟨⟨p, hp_diag⟩, hp_proj⟩
    induction p using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hp_diag
      simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hp_proj
      have hu : (⟦u⟧ : VertOrb σ) = o := by rcases hp_proj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hv : (⟦v⟧ : VertOrb σ) = o := by rcases hp_proj with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
      have hcard : 2 ≤ Fintype.card {x : Fin n // (⟦x⟧ : VertOrb σ) = o} :=
        Fintype.one_lt_card_iff.mpr ⟨⟨u, hu⟩, ⟨v, hv⟩, fun h => huv (congrArg Subtype.val h)⟩
      simpa [l, orbLen] using hcard
  let dFun : ∀ (p : Fin n × Fin n),
      ((⟦p.1⟧ : VertOrb σ) = o ∧ (⟦p.2⟧ : VertOrb σ) = o ∧ p.1 ≠ p.2) → D := fun p h =>
    let a := eo.symm ⟨p.1, h.1⟩
    let b := eo.symm ⟨p.2, h.2.1⟩
    have hab : a ≠ b := fun heq => h.2.2 (by
      have := congrArg (fun z => (eo z).1) heq
      simpa [a, b] using this)
    let d := min (a - b).val (b - a).val
    have hd1 : 1 ≤ d := by
      have h1 : (a - b).val ≠ 0 := fun hz => hab (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz))
      have h2' : (b - a).val ≠ 0 := fun hz => hab.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz))
      exact Nat.le_min.mpr ⟨Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2'⟩
    have hd2 : d ≤ l / 2 := by
      have hsum : (a - b).val + (b - a).val = l := by
        rw [show b - a = -(a - b) by ring]
        exact hneg_sum (a - b) (sub_ne_zero.mpr hab)
      omega
    ⟨d, Finset.mem_Icc.mpr ⟨hd1, hd2⟩⟩
  let toD : fib → D := fun e =>
    have h2 : 2 ≤ l := hl2 e
    Quot.liftOn e.1.1 (fun p =>
      if h : (⟦p.1⟧ : VertOrb σ) = o ∧ (⟦p.2⟧ : VertOrb σ) = o ∧ p.1 ≠ p.2 then
        dFun p h
      else
        ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩) (fun p q hpq => by
      rcases hpq with ⟨x, y⟩ | ⟨x, y⟩
      · rfl
      · split_ifs with h1 h2 h2
        · apply Subtype.ext
          exact min_comm _ _
        · exfalso; exact h2 ⟨h1.2.1, h1.1, h1.2.2.symm⟩
        · exfalso; exact h1 ⟨h2.2.1, h2.1, h2.2.2.symm⟩
        · rfl)
  have toD_val : ∀ (u v : Fin n) (hdiag : ¬s(u, v).IsDiag)
      (hproj : edgeProj σ ⟨s(u, v), hdiag⟩ = s(o, o))
      (hu : (⟦u⟧ : VertOrb σ) = o) (hv : (⟦v⟧ : VertOrb σ) = o) (huv : u ≠ v),
      toD ⟨⟨s(u, v), hdiag⟩, hproj⟩ = dFun (u, v) ⟨hu, hv, huv⟩ := by
    intro u v hdiag hproj hu hv huv
    have hc : (⟦u⟧ : VertOrb σ) = o ∧ (⟦v⟧ : VertOrb σ) = o ∧ u ≠ v := ⟨hu, hv, huv⟩
    change (if h : (⟦u⟧ : VertOrb σ) = o ∧ (⟦v⟧ : VertOrb σ) = o ∧ u ≠ v then
      dFun (u, v) h else _) = _
    rw [dif_pos hc]
  have htoD_inv : ∀ e₁ e₂ : fib,
      @MulAction.orbitRel (Subgroup.zpowers σ) fib _ act e₁ e₂ ↔ toD e₁ = toD e₂ := by
    intro e₁ e₂
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    rcases e₁ with ⟨⟨p₁, hp₁_diag⟩, hp₁_proj⟩
    rcases e₂ with ⟨⟨p₂, hp₂_diag⟩, hp₂_proj⟩
    induction p₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction p₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hu₁ : (⟦u₁⟧ : VertOrb σ) = o := by
          simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hp₁_proj
          rcases hp₁_proj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
        have hv₁ : (⟦v₁⟧ : VertOrb σ) = o := by
          simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hp₁_proj
          rcases hp₁_proj with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
        have hu₂ : (⟦u₂⟧ : VertOrb σ) = o := by
          simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hp₂_proj
          rcases hp₂_proj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
        have hv₂ : (⟦v₂⟧ : VertOrb σ) = o := by
          simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hp₂_proj
          rcases hp₂_proj with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
        have hu₁v₁ : u₁ ≠ v₁ := by simpa [Sym2.mk_isDiag_iff] using hp₁_diag
        have hu₂v₂ : u₂ ≠ v₂ := by simpa [Sym2.mk_isDiag_iff] using hp₂_diag
        let a₁ := eo.symm ⟨u₁, hu₁⟩
        let b₁ := eo.symm ⟨v₁, hv₁⟩
        let a₂ := eo.symm ⟨u₂, hu₂⟩
        let b₂ := eo.symm ⟨v₂, hv₂⟩
        have htoD₁ : (toD ⟨⟨s(u₁, v₁), hp₁_diag⟩, hp₁_proj⟩).1 =
            min (a₁ - b₁).val (b₁ - a₁).val := by
          rw [toD_val u₁ v₁ hp₁_diag hp₁_proj hu₁ hv₁ hu₁v₁]
        have htoD₂ : (toD ⟨⟨s(u₂, v₂), hp₂_diag⟩, hp₂_proj⟩).1 =
            min (a₂ - b₂).val (b₂ - a₂).val := by
          rw [toD_val u₂ v₂ hp₂_diag hp₂_proj hu₂ hv₂ hu₂v₂]
        have hshift2 : ∀ (k : ℤ),
            (⟨σ ^ k, k, rfl⟩ : Subgroup.zpowers σ) •
              (⟨⟨s(u₂, v₂), hp₂_diag⟩, hp₂_proj⟩ : fib) = ⟨⟨s(u₁, v₁), hp₁_diag⟩, hp₁_proj⟩ ↔
            s(a₂ + (k : ZMod l), b₂ + (k : ZMod l)) = s(a₁, b₁) := by
          intro k
          have h1 : (σ ^ k) u₂ = (eo (a₂ + (k : ZMod l))).1 := by
            have := heo a₂ k
            simpa [a₂] using this.symm
          have h2 : (σ ^ k) v₂ = (eo (b₂ + (k : ZMod l))).1 := by
            have := heo b₂ k
            simpa [b₂] using this.symm
          have hu1_eq : u₁ = (eo a₁).1 := by simp [a₁]
          have hv1_eq : v₁ = (eo b₁).1 := by simp [b₁]
          have hgoal : ((⟨σ ^ k, k, rfl⟩ : Subgroup.zpowers σ) •
              (⟨⟨s(u₂, v₂), hp₂_diag⟩, hp₂_proj⟩ : fib) = ⟨⟨s(u₁, v₁), hp₁_diag⟩, hp₁_proj⟩) ↔
              Sym2.map (σ ^ k) s(u₂, v₂) = s(u₁, v₁) :=
            ⟨fun h => congrArg (fun x => x.1.1) h, fun h => Subtype.ext (Subtype.ext h)⟩
          rw [hgoal, Sym2.map_mk, h1, h2, hu1_eq, hv1_eq, Sym2.eq_iff, Sym2.eq_iff]
          constructor
          · rintro (⟨hL, hR⟩ | ⟨hL, hR⟩)
            · exact Or.inl ⟨eo.injective (Subtype.ext hL), eo.injective (Subtype.ext hR)⟩
            · exact Or.inr ⟨eo.injective (Subtype.ext hL), eo.injective (Subtype.ext hR)⟩
          · rintro (⟨hL, hR⟩ | ⟨hL, hR⟩)
            · exact Or.inl ⟨congrArg (fun z => (eo z).1) hL, congrArg (fun z => (eo z).1) hR⟩
            · exact Or.inr ⟨congrArg (fun z => (eo z).1) hL, congrArg (fun z => (eo z).1) hR⟩
        constructor
        · rintro ⟨⟨_, k, rfl⟩, hk⟩
          have hs := (hshift2 k).mp hk
          rw [Sym2.eq_iff] at hs
          apply Subtype.ext
          rw [htoD₁, htoD₂]
          rcases hs with ⟨hL, hR⟩ | ⟨hL, hR⟩
          · have hd : a₂ - b₂ = a₁ - b₁ := by rw [← hL, ← hR]; ring
            have hd' : b₂ - a₂ = b₁ - a₁ := by rw [← hL, ← hR]; ring
            rw [hd, hd']
          · have hd : a₂ - b₂ = b₁ - a₁ := by rw [← hL, ← hR]; ring
            have hd' : b₂ - a₂ = a₁ - b₁ := by rw [← hL, ← hR]; ring
            rw [hd, hd', min_comm]
        · intro hdeq
          have hval : min (a₁ - b₁).val (b₁ - a₁).val = min (a₂ - b₂).val (b₂ - a₂).val := by
            simpa only [htoD₁, htoD₂] using congrArg Subtype.val hdeq
          have hsum1 : (a₁ - b₁).val + (b₁ - a₁).val = l := by
            have hne1 : a₁ ≠ b₁ := fun h => hp₁_diag (by
              have := congrArg (fun z => (eo z).1) h
              simp [a₁, b₁] at this; simp [this])
            rw [show b₁ - a₁ = -(a₁ - b₁) by ring]
            exact hneg_sum (a₁ - b₁) (sub_ne_zero.mpr hne1)
          have hsum2 : (a₂ - b₂).val + (b₂ - a₂).val = l := by
            have hne2 : a₂ ≠ b₂ := fun h => hp₂_diag (by
              have := congrArg (fun z => (eo z).1) h
              simp [a₂, b₂] at this; simp [this])
            rw [show b₂ - a₂ = -(a₂ - b₂) by ring]
            exact hneg_sum (a₂ - b₂) (sub_ne_zero.mpr hne2)
          have hcases : a₁ - b₁ = a₂ - b₂ ∨ a₁ - b₁ = b₂ - a₂ := by
            rcases min_cases (a₁ - b₁).val (b₁ - a₁).val with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
            rcases min_cases (a₂ - b₂).val (b₂ - a₂).val with ⟨hm2, _⟩ | ⟨hm2, _⟩
            · left; exact ZMod.val_injective l (by omega)
            · right; exact ZMod.val_injective l (by omega)
            · right; exact ZMod.val_injective l (by omega)
            · left; exact ZMod.val_injective l (by omega)
          rcases hcases with heq | heq
          · refine ⟨⟨σ ^ ((a₁ - a₂).val : ℤ), (a₁ - a₂).val, rfl⟩, (hshift2 _).mpr ?_⟩
            rw [Sym2.eq_iff]; left
            have hk_cast : (((a₁ - a₂).val : ℤ) : ZMod l) = a₁ - a₂ := by simp
            rw [hk_cast]
            constructor
            · ring
            · linear_combination heq
          · refine ⟨⟨σ ^ ((b₁ - a₂).val : ℤ), (b₁ - a₂).val, rfl⟩, (hshift2 _).mpr ?_⟩
            rw [Sym2.eq_iff]; right
            have hk_cast : (((b₁ - a₂).val : ℤ) : ZMod l) = b₁ - a₂ := by simp
            rw [hk_cast]
            constructor
            · ring
            · linear_combination -heq
  have htoD_surj : Function.Surjective toD := by
    rintro ⟨d, hd⟩
    rw [Finset.mem_Icc] at hd
    obtain ⟨hd1, hd2⟩ := hd
    have hdl : d < l := by omega
    have hd_ne : (d : ZMod l) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hdl, ZMod.val_zero] at hv
      omega
    have he_diag : ¬ (s((eo 0).1, (eo (d : ZMod l)).1)).IsDiag := by
      rw [Sym2.mk_isDiag_iff]
      intro h
      exact hd_ne.symm (eo.injective (Subtype.ext h))
    have h0d : (eo 0).1 ≠ (eo (d : ZMod l)).1 := by simpa [Sym2.mk_isDiag_iff] using he_diag
    have he_proj : edgeProj σ ⟨s((eo 0).1, (eo (d : ZMod l)).1), he_diag⟩ = s(o, o) := by
      simp [edgeProj, (eo 0).2, (eo (d : ZMod l)).2]
    refine ⟨⟨⟨s((eo 0).1, (eo (d : ZMod l)).1), he_diag⟩, he_proj⟩, Subtype.ext ?_⟩
    rw [toD_val (eo 0).1 (eo (d : ZMod l)).1 he_diag he_proj (eo 0).2 (eo (d : ZMod l)).2 h0d]
    change min (eo.symm (eo 0) - eo.symm (eo (d : ZMod l))).val
        (eo.symm (eo (d : ZMod l)) - eo.symm (eo 0)).val = d
    simp only [Equiv.symm_apply_apply, sub_zero, zero_sub, ZMod.val_natCast_of_lt hdl]
    have hsumd := hneg_sum (d : ZMod l) hd_ne
    rw [ZMod.val_natCast_of_lt hdl] at hsumd
    rw [Nat.eq_sub_of_add_eq' hsumd]
    omega
  let qEquiv : Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act) ≃ D :=
    { toFun := Quotient.lift toD (fun _ _ h => (htoD_inv _ _).mp h)
      invFun := fun d => ⟦Classical.choose (htoD_surj d)⟧
      left_inv := fun q => Quotient.inductionOn q fun e =>
        Quotient.sound ((htoD_inv _ _).mpr (Classical.choose_spec (htoD_surj (toD e))))
      right_inv := fun d => Classical.choose_spec (htoD_surj d) }
  have hcard : @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act))
        (Fintype.ofFinite _) =
      Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act)) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hcard, Fintype.card_congr qEquiv, hD_card]

private lemma lift_shifts {a b : ℕ} [NeZero a] [NeZero b] (x : ZMod a) (y : ZMod b)
    (hx : ZMod.castHom (Nat.gcd_dvd_left a b) (ZMod (Nat.gcd a b)) x =
      ZMod.castHom (Nat.gcd_dvd_right a b) (ZMod (Nat.gcd a b)) y) :
    ∃ k : ℤ, (k : ZMod a) = x ∧ (k : ZMod b) = y := by
  obtain ⟨i, rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨j, rfl⟩ := ZMod.natCast_zmod_surjective y
  simp only [map_natCast] at hx
  obtain ⟨k, hi, hj⟩ := Nat.chineseRemainder' ((ZMod.natCast_eq_natCast_iff i j _).mp hx)
  exact ⟨k, by simpa using (ZMod.natCast_eq_natCast_iff k i a).mpr hi,
    by simpa using (ZMod.natCast_eq_natCast_iff k j b).mpr hj⟩

private lemma card_offdiag_fiber {n : ℕ} (σ : Equiv.Perm (Fin n)) (o₁ o₂ : VertOrb σ)
    (ho : o₁ ≠ o₂) :
    let fib := {e : Edge n // edgeProj σ e = s(o₁, o₂)}
    let act : MulAction (Subgroup.zpowers σ) fib :=
      { smul := fun g e => ⟨edgeAct g.1 e.1, by
          rcases g.2 with ⟨k, hk⟩
          rw [← hk, edgeProj_zpow, e.2]⟩
        one_smul := fun e => Subtype.ext (one_smul (Equiv.Perm (Fin n)) e.1)
        mul_smul := fun g h e => Subtype.ext (mul_smul g.1 h.1 e.1) }
    @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act))
      (Fintype.ofFinite _) = Nat.gcd (orbLen σ o₁) (orbLen σ o₂) := by
  classical
  intro fib act
  let : MulAction (Subgroup.zpowers σ) fib := act
  let l₁ := orbLen σ o₁
  let l₂ := orbLen σ o₂
  have hl₁ : 0 < l₁ := orbLen_pos σ o₁
  have hl₂ : 0 < l₂ := orbLen_pos σ o₂
  have : NeZero l₁ := ⟨hl₁.ne'⟩
  have : NeZero l₂ := ⟨hl₂.ne'⟩
  let g := Nat.gcd l₁ l₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left l₂ hl₁
  have : NeZero g := ⟨hg_pos.ne'⟩
  rcases orb_equiv_zmod σ o₁ with ⟨e₁, he₁⟩
  rcases orb_equiv_zmod σ o₂ with ⟨e₂, he₂⟩
  let fromPair : ZMod l₁ × ZMod l₂ → fib := fun ab =>
    have hne : (e₁ ab.1).1 ≠ (e₂ ab.2).1 := by
      intro heq
      apply ho
      rw [← (e₁ ab.1).2, ← (e₂ ab.2).2, heq]
    ⟨⟨s((e₁ ab.1).1, (e₂ ab.2).1), by simp [Sym2.mk_isDiag_iff, hne]⟩, by
      simp only [edgeProj, Sym2.map_mk, (e₁ ab.1).2, (e₂ ab.2).2]⟩
  have hfrom_bij : Function.Bijective fromPair := by
    constructor
    · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h' : s((e₁ a₁).1, (e₂ b₁).1) = s((e₁ a₂).1, (e₂ b₂).1) :=
        congrArg (fun x => x.1.1) h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (e₁.injective (Subtype.ext h1)) (e₂.injective (Subtype.ext h2))
      · exfalso
        apply ho
        have := congrArg (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n))) h1
        simpa only [(e₁ a₁).2, (e₂ b₂).2] using this
    · rintro ⟨⟨p, hp⟩, hproj⟩
      induction p using Sym2.ind with
      | _ u v =>
        simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hproj
        rcases hproj with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · refine ⟨(e₁.symm ⟨u, hu⟩, e₂.symm ⟨v, hv⟩), Subtype.ext (Subtype.ext ?_)⟩
          simp [fromPair]
        · refine ⟨(e₁.symm ⟨v, hv⟩, e₂.symm ⟨u, hu⟩), Subtype.ext (Subtype.ext ?_)⟩
          simp [fromPair, Sym2.eq_swap]
  let toPair : fib ≃ ZMod l₁ × ZMod l₂ := (Equiv.ofBijective fromPair hfrom_bij).symm
  have hact_pair : ∀ (x : fib) (k : ℤ),
      toPair ((⟨σ ^ k, k, rfl⟩ : Subgroup.zpowers σ) • x) =
        ((toPair x).1 + (k : ZMod l₁), (toPair x).2 + (k : ZMod l₂)) := by
    intro x k
    obtain ⟨⟨a, b⟩, rfl⟩ := toPair.symm.surjective x
    have hstep : (⟨σ ^ k, k, rfl⟩ : Subgroup.zpowers σ) • (toPair.symm (a, b)) =
        fromPair (a + (k : ZMod l₁), b + (k : ZMod l₂)) := by
      apply Subtype.ext; apply Subtype.ext
      change s((σ ^ k) (e₁ a).1, (σ ^ k) (e₂ b).1) =
        s((e₁ (a + (k : ZMod l₁))).1, (e₂ (b + (k : ZMod l₂))).1)
      rw [he₁ a k, he₂ b k]
    calc toPair ((⟨σ ^ k, k, rfl⟩ : Subgroup.zpowers σ) • (toPair.symm (a, b)))
        = toPair (fromPair (a + (k : ZMod l₁), b + (k : ZMod l₂))) := congrArg toPair hstep
      _ = (a + (k : ZMod l₁), b + (k : ZMod l₂)) := toPair.apply_symm_apply _
      _ = ((toPair (toPair.symm (a, b))).1 + (k : ZMod l₁),
            (toPair (toPair.symm (a, b))).2 + (k : ZMod l₂)) := by simp
  let c₁ : ZMod l₁ →+* ZMod g := ZMod.castHom (Nat.gcd_dvd_left l₁ l₂) (ZMod g)
  let c₂ : ZMod l₂ →+* ZMod g := ZMod.castHom (Nat.gcd_dvd_right l₁ l₂) (ZMod g)
  let toG : fib → ZMod g := fun x => c₁ (toPair x).1 - c₂ (toPair x).2
  have htoG_inv : ∀ x y : fib,
      @MulAction.orbitRel (Subgroup.zpowers σ) fib _ act x y ↔ toG x = toG y := by
    intro x y
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨_, k, rfl⟩, rfl⟩
      dsimp only [toG]
      rw [hact_pair]
      simp only [map_add, map_intCast]
      ring
    · intro hxy
      rcases hx : toPair x with ⟨a₁, b₁⟩
      rcases hy : toPair y with ⟨a₂, b₂⟩
      have hdiff : c₁ (a₂ - a₁) = c₂ (b₂ - b₁) := by
        have h' : c₁ a₁ - c₂ b₁ = c₁ a₂ - c₂ b₂ := by simpa [toG, hx, hy] using hxy
        rw [map_sub, map_sub]
        linear_combination -h'
      obtain ⟨k, hk1, hk2⟩ := lift_shifts (a₂ - a₁) (b₂ - b₁) hdiff
      refine ⟨⟨σ ^ (-k), -k, rfl⟩, toPair.injective ?_⟩
      rw [hact_pair, hx, hy]
      simp only [Int.cast_neg]
      rw [hk1, hk2]
      ext <;> ring
  have htoG_surj : Function.Surjective toG := by
    intro r
    refine ⟨toPair.symm ((r.val : ZMod l₁), 0), ?_⟩
    simp only [toG, Equiv.apply_symm_apply, map_zero, sub_zero]
    have hnat : (r.val : ZMod l₁) = ((r.val : ℕ) : ZMod l₁) := rfl
    rw [map_natCast, ZMod.natCast_zmod_val]
  let qEquiv : Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act) ≃ ZMod g :=
    { toFun := Quotient.lift toG (fun _ _ h => (htoG_inv _ _).mp h)
      invFun := fun r => ⟦Classical.choose (htoG_surj r)⟧
      left_inv := fun q => Quotient.inductionOn q fun x =>
        Quotient.sound ((htoG_inv _ _).mpr (Classical.choose_spec (htoG_surj (toG x))))
      right_inv := fun r => Classical.choose_spec (htoG_surj r) }
  have hcard : @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act))
        (Fintype.ofFinite _) =
      Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act)) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hcard, Fintype.card_congr qEquiv, ZMod.card g]

private lemma card_edgeOrbits {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    @Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)))
        (Fintype.ofFinite _) =
      ∑ k ∈ Finset.Icc 1 n, (if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k) * (k / 2) +
      ∑ k ∈ Finset.Icc 1 n, (if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k).choose 2 * k +
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ioo a (n + 1),
        (if a = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count a) *
        (if b = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count b) * Nat.gcd a b := by
  classical
  let fib := fun p : Sym2 (VertOrb σ) => {e : Edge n // edgeProj σ e = p}
  let act : ∀ p, MulAction (Subgroup.zpowers σ) (fib p) := fun p =>
    { smul := fun g e => ⟨edgeAct g.1 e.1, by rcases g.2 with ⟨k, hk⟩; rw [← hk, edgeProj_zpow, e.2]⟩
      one_smul := fun e => Subtype.ext (one_smul (Equiv.Perm (Fin n)) e.1)
      mul_smul := fun g h e => Subtype.ext (mul_smul g.1 h.1 e.1) }
  let fromSig : (Σ p : Sym2 (VertOrb σ),
        Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) (fib p) _ (act p))) →
      Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)) :=
    fun ⟨_, q⟩ => Quotient.lift (fun e => ⟦e.1⟧) (fun e₁ e₂ h => by
      change @MulAction.orbitRel (Subgroup.zpowers σ) _ _ (act _) e₁ e₂ at h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
      rcases h with ⟨⟨_, m, rfl⟩, hm⟩
      exact (Quotient.sound ((orbitRel_edge_iff σ e₂.1 e₁.1).mpr ⟨m, congrArg Subtype.val hm⟩)).symm) q
  have hbij : Function.Bijective fromSig := by
    constructor
    · rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
      induction q₁ using Quotient.inductionOn with
      | _ e₁ =>
        induction q₂ using Quotient.inductionOn with
        | _ e₂ =>
          have hrel : MulAction.orbitRel (Subgroup.zpowers σ) (Edge n) e₁.1 e₂.1 :=
            Quotient.exact heq
          rw [orbitRel_edge_iff] at hrel
          rcases hrel with ⟨k, hk⟩
          have hp : p₁ = p₂ := by
            rw [← e₁.2, ← e₂.2, ← hk, edgeProj_zpow]
          subst hp
          congr 1
          refine (Quotient.sound ?_).symm
          change @MulAction.orbitRel (Subgroup.zpowers σ) _ _ (act p₁) e₂ e₁
          rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
          exact ⟨⟨σ ^ k, k, rfl⟩, Subtype.ext hk⟩
    · intro q
      induction q using Quotient.inductionOn with
      | _ e => exact ⟨⟨edgeProj σ e, ⟦⟨e, rfl⟩⟧⟩, rfl⟩
  have hcard_sig : @Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)))
        (Fintype.ofFinite _) =
      ∑ p : Sym2 (VertOrb σ),
        @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) (fib p) _ (act p)))
          (Fintype.ofFinite _) := by
    have heq1 : @Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)))
          (Fintype.ofFinite _) =
        Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n))) := by
      congr 1; exact Subsingleton.elim _ _
    rw [heq1, ← Fintype.card_congr (Equiv.ofBijective fromSig hbij), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1; exact Subsingleton.elim _ _
  rw [hcard_sig]
  let fpair : Sym2 (VertOrb σ) → ℕ := fun p =>
    @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) (fib p) _ (act p)))
      (Fintype.ofFinite _)
  have hf_diag : ∀ o : VertOrb σ, fpair s(o, o) = orbLen σ o / 2 := by
    intro o
    convert card_diag_fiber σ o
  have hf_off : ∀ o₁ o₂ : VertOrb σ, o₁ ≠ o₂ → fpair s(o₁, o₂) = Nat.gcd (orbLen σ o₁) (orbLen σ o₂) := by
    intro o₁ o₂ ho
    convert card_offdiag_fiber σ o₁ o₂ ho
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Sym2 (VertOrb σ) => p.IsDiag)]
  have hdiag_sum : ∑ p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => p.IsDiag), fpair p =
      ∑ k ∈ Finset.Icc 1 n,
        (if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k) * (k / 2) := by
    let diagMap : VertOrb σ → {p : Sym2 (VertOrb σ) // p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => p.IsDiag)} :=
      fun o => ⟨s(o, o), by simp⟩
    have hdiag_bij : Function.Bijective diagMap := by
      constructor
      · intro o₁ o₂ h
        have h' := congrArg Subtype.val h
        rw [Sym2.eq_iff] at h'
        tauto
      · rintro ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ o₁ o₂ =>
          have ho : o₁ = o₂ := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at hp
            exact hp
          subst ho
          exact ⟨o₁, rfl⟩
    let he : {p : Sym2 (VertOrb σ) // p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => p.IsDiag)} ≃
        VertOrb σ := (Equiv.ofBijective diagMap hdiag_bij).symm
    have hsum1 : ∑ p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => p.IsDiag), fpair p =
        ∑ o : VertOrb σ, orbLen σ o / 2 := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun p : Sym2 (VertOrb σ) => p.IsDiag)) fpair]
      rw [← Fintype.sum_equiv he.symm (fun o => orbLen σ o / 2) (fun p => fpair p.1) (fun o => (hf_diag o).symm)]
    rw [hsum1]
    have hfib : (∑ o : VertOrb σ, orbLen σ o / 2) =
        ∑ k ∈ Finset.Icc 1 n, ∑ o ∈ Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = k),
          orbLen σ o / 2 := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun o _ => ?_) _
      exact Finset.mem_Icc.mpr ⟨orbLen_pos σ o, orbLen_le σ o⟩
    rw [hfib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hconst : ∑ o ∈ Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = k), orbLen σ o / 2 =
        (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = k)).card * (k / 2) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl ?_
      intro o ho
      rw [(Finset.mem_filter.mp ho).2]
    rw [hconst, orbLen_count σ k hk1]
  have hoff_sum : ∑ p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => ¬p.IsDiag), fpair p =
      ∑ k ∈ Finset.Icc 1 n,
        (if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k).choose 2 * k +
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ioo a (n + 1),
        (if a = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count a) *
        (if b = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count b) * Nat.gcd a b := by
    apply Nat.mul_left_cancel (by norm_num : 0 < 2)
    have hordered : 2 * ∑ p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => ¬p.IsDiag), fpair p =
        ∑ o₁ : VertOrb σ, ∑ o₂ ∈ Finset.univ.filter (· ≠ o₁), Nat.gcd (orbLen σ o₁) (orbLen σ o₂) := by
      let S := (Finset.univ : Finset (VertOrb σ × VertOrb σ)).filter (fun x => x.1 ≠ x.2)
      have hS_sum : ∑ x ∈ S, Nat.gcd (orbLen σ x.1) (orbLen σ x.2) =
          ∑ o₁ : VertOrb σ, ∑ o₂ ∈ Finset.univ.filter (· ≠ o₁), Nat.gcd (orbLen σ o₁) (orbLen σ o₂) := by
        dsimp [S]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun o₁ _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun o₂ _ => ?_
        simp [ne_comm]
      rw [← hS_sum]
      have hfib_S : ∑ x ∈ S, Nat.gcd (orbLen σ x.1) (orbLen σ x.2) =
          ∑ p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => ¬p.IsDiag),
            ∑ x ∈ S.filter (fun x => s(x.1, x.2) = p), Nat.gcd (orbLen σ x.1) (orbLen σ x.2) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun x hx => ?_) _
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at hx ⊢
        exact hx
      rw [hfib_S, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro p hp
      induction p using Sym2.ind with
      | _ o₁ o₂ =>
        have ho : o₁ ≠ o₂ := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at hp
          exact hp
        have hfilt : S.filter (fun x => s(x.1, x.2) = s(o₁, o₂)) = {(o₁, o₂), (o₂, o₁)} := by
          ext ⟨x₁, x₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> tauto
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨ho, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨ho.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfilt, Finset.sum_pair (by simp [ho]), hf_off o₁ o₂ ho, Nat.gcd_comm (orbLen σ o₂) (orbLen σ o₁)]
        ring
    rw [hordered]
    have hsplit : (∑ o₁ : VertOrb σ, ∑ o₂ ∈ Finset.univ.filter (· ≠ o₁), Nat.gcd (orbLen σ o₁) (orbLen σ o₂)) =
        ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          (if a = b then (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card *
              ((Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card - 1) * a
           else (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card *
              (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = b)).card * Nat.gcd a b) := by
      have h1 : ∀ o₁ : VertOrb σ,
          ∑ o₂ ∈ Finset.univ.filter (· ≠ o₁), Nat.gcd (orbLen σ o₁) (orbLen σ o₂) =
            ∑ b ∈ Finset.Icc 1 n,
              (Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁)).card *
                Nat.gcd (orbLen σ o₁) b := by
        intro o₁
        have hfib2 : ∑ o₂ ∈ Finset.univ.filter (· ≠ o₁), Nat.gcd (orbLen σ o₁) (orbLen σ o₂) =
            ∑ b ∈ Finset.Icc 1 n,
              ∑ o₂ ∈ (Finset.univ.filter (· ≠ o₁)).filter (fun o₂ => orbLen σ o₂ = b),
                Nat.gcd (orbLen σ o₁) (orbLen σ o₂) := by
          symm
          refine Finset.sum_fiberwise_of_maps_to (fun o₂ _ => ?_) _
          exact Finset.mem_Icc.mpr ⟨orbLen_pos σ o₂, orbLen_le σ o₂⟩
        rw [hfib2]
        refine Finset.sum_congr rfl ?_
        intro b _
        have hfilt_eq : (Finset.univ.filter (· ≠ o₁)).filter (fun o₂ => orbLen σ o₂ = b) =
            Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁) := by
          ext o₂; simp [and_comm]
        rw [hfilt_eq]
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl ?_
        intro o₂ ho₂
        rw [(Finset.mem_filter.mp ho₂).2.1]
      simp_rw [h1]
      have hfib1 : (∑ o₁ : VertOrb σ, ∑ b ∈ Finset.Icc 1 n,
            (Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁)).card *
              Nat.gcd (orbLen σ o₁) b) =
          ∑ a ∈ Finset.Icc 1 n, ∑ o₁ ∈ Finset.univ.filter (fun o₁ : VertOrb σ => orbLen σ o₁ = a),
            ∑ b ∈ Finset.Icc 1 n,
              (Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁)).card *
                Nat.gcd (orbLen σ o₁) b := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun o₁ _ => ?_) _
        exact Finset.mem_Icc.mpr ⟨orbLen_pos σ o₁, orbLen_le σ o₁⟩
      rw [hfib1]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro b _
      split_ifs with hab
      · subst hab
        have hc : ∀ o₁ ∈ Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a),
            (Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = a ∧ o₂ ≠ o₁)).card *
              Nat.gcd (orbLen σ o₁) a =
            ((Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card - 1) * a := by
          intro o₁ ho₁
          have ha1 : orbLen σ o₁ = a := (Finset.mem_filter.mp ho₁).2
          rw [ha1, Nat.gcd_self]
          have hsub : Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = a ∧ o₂ ≠ o₁) =
              (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).erase o₁ := by
            ext o₂; simp [and_comm]
          rw [hsub, Finset.card_erase_of_mem ho₁]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_assoc]
      · have hc : ∀ o₁ ∈ Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a),
            (Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁)).card *
              Nat.gcd (orbLen σ o₁) b =
            (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = b)).card * Nat.gcd a b := by
          intro o₁ ho₁
          have ha1 : orbLen σ o₁ = a := (Finset.mem_filter.mp ho₁).2
          rw [ha1]
          have hsub : Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁) =
              Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = b) := by
            ext o₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
            intro hb hne
            subst hne
            exact hab (ha1.symm.trans hb)
          rw [hsub]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_assoc]
    rw [hsplit]
    let c : ℕ → ℕ := fun k =>
      if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k
    have hrep : ∀ k ∈ Finset.Icc 1 n,
        (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = k)).card = c k :=
      fun k hk => orbLen_count σ k (Finset.mem_Icc.mp hk).1
    have hsplit2 :
        (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          if a = b then (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card *
              ((Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card - 1) * a
          else (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card *
              (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = b)).card * Nat.gcd a b) =
        ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          (if a = b then c a * (c a - 1) * a else c a * c b * Nat.gcd a b) := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      rw [hrep a ha, hrep b hb]
    rw [hsplit2]
    have hsplit_ab :
        (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          if a = b then c a * (c a - 1) * a else c a * c b * Nat.gcd a b) =
        (∑ k ∈ Finset.Icc 1 n, c k * (c k - 1) * k) +
        (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ioo a (n + 1), c a * c b * Nat.gcd a b) +
        (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ioo a (n + 1), c a * c b * Nat.gcd a b) := by
      have hrow : ∀ a ∈ Finset.Icc 1 n,
          (∑ b ∈ Finset.Icc 1 n,
            if a = b then c a * (c a - 1) * a else c a * c b * Nat.gcd a b) =
          c a * (c a - 1) * a +
            (∑ b ∈ Finset.Ioo a (n + 1), c a * c b * Nat.gcd a b) +
            (∑ b ∈ Finset.Ico 1 a, c a * c b * Nat.gcd a b) := by
        intro a ha
        have ha_mem := Finset.mem_Icc.mp ha
        have hpart : Finset.Icc 1 n = insert a (Finset.Ioo a (n + 1) ∪ Finset.Ico 1 a) := by
          ext b; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
            Finset.mem_Ioo, Finset.mem_Ico]; omega
        rw [hpart, Finset.sum_insert (by simp), if_pos rfl]
        rw [Finset.sum_union (Finset.disjoint_left.mpr (by intro b hb1 hb2; simp at hb1 hb2; omega))]
        have hs1 : ∑ b ∈ Finset.Ioo a (n + 1),
            (if a = b then c a * (c a - 1) * a else c a * c b * Nat.gcd a b) =
            ∑ b ∈ Finset.Ioo a (n + 1), c a * c b * Nat.gcd a b :=
          Finset.sum_congr rfl (fun b hb => if_neg (by simp at hb; omega))
        have hs2 : ∑ b ∈ Finset.Ico 1 a,
            (if a = b then c a * (c a - 1) * a else c a * c b * Nat.gcd a b) =
            ∑ b ∈ Finset.Ico 1 a, c a * c b * Nat.gcd a b :=
          Finset.sum_congr rfl (fun b hb => if_neg (by simp at hb; omega))
        rw [hs1, hs2]
        ring
      rw [Finset.sum_congr rfl hrow]
      simp_rw [Finset.sum_add_distrib]
      have hswap : (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ico 1 a, c a * c b * Nat.gcd a b) =
          ∑ b ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Ioo b (n + 1), c b * c a * Nat.gcd b a := by
        let T := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun x => x.1 < x.2)
        have hT1 : ∑ x ∈ T, c x.1 * c x.2 * Nat.gcd x.1 x.2 =
            ∑ b ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Ioo b (n + 1), c b * c a * Nat.gcd b a := by
          dsimp [T]
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
          omega
        have hT2 : ∑ x ∈ T, c x.1 * c x.2 * Nat.gcd x.1 x.2 =
            ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ico 1 a, c a * c b * Nat.gcd a b := by
          have hT_swap : ∑ x ∈ T, c x.1 * c x.2 * Nat.gcd x.1 x.2 =
              ∑ x ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun x => x.2 < x.1),
                c x.1 * c x.2 * Nat.gcd x.1 x.2 := by
            refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [T, Finset.mem_filter, Finset.mem_product] at hx ⊢
              exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
            · intro x y _ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
            · intro y hy
              simp only [T, Finset.mem_filter, Finset.mem_product] at hy ⊢
              exact ⟨(y.2, y.1), ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩, rfl⟩
            · intro x _; rw [Nat.gcd_comm]; ring
          rw [hT_swap, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_mem := Finset.mem_Icc.mp ha
          rw [← Finset.sum_filter]
          congr 1
          ext b
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
          omega
        rw [← hT2, hT1]
      rw [hswap]
    rw [hsplit_ab]
    have hchoose : ∀ k ∈ Finset.Icc 1 n, 2 * ((c k).choose 2 * k) = c k * (c k - 1) * k := by
      intro k _
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ c k * (c k - 1) := by
        rcases Nat.even_or_odd (c k) with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨q * (c k - 1), by rw [hq]; ring⟩
        · have hpred : c k - 1 = 2 * q := by omega
          exact ⟨c k * q, by rw [hpred]; ring⟩
      rw [← mul_assoc, Nat.mul_div_cancel' hdvd]
    rw [Nat.mul_add, Finset.mul_sum, Finset.sum_congr rfl hchoose]
    ring
  rw [hdiag_sum, hoff_sum]
  ring

end OMA.P_mo_285694

open OMA.S_mo_285694 OMA.P_mo_285694 in
theorem OMA.solution : type_of% @OMA.S_mo_285694.main := by
  intro n C
  classical
  dsimp only
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (Edge n → Fin C)
  rw [Fintype.card_perm, Fintype.card_fin] at hburn
  have hcard_eq : Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Edge n → Fin C))) =
      @Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Edge n → Fin C)))
        (Fintype.ofFinite _) := by
    congr 1; exact Subsingleton.elim _ _
  rw [← hcard_eq, ← hburn]
  refine Finset.sum_congr rfl ?_
  intro σ _
  have hfix_eq : Fintype.card (MulAction.fixedBy (Edge n → Fin C) σ) =
      C ^ @Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)))
        (Fintype.ofFinite _) := by
    convert card_fixedBy_coloring n C σ
  rw [hfix_eq, card_edgeOrbits σ]
