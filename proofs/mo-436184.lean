import OMAStatements.S_mo_436184
import Mathlib.Algebra.Group.ULift
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Tactic

/-!
Use the lamplighter generators that move the cursor one step to the right, with an optional
toggle of the lamp at the departing position. In the region with cursor and lamps in
`[0, 2^r)`, delete the states for which all of the preceding `r` positions are in that
interval and unlit. Each point can sweep its way out in at most `r` steps. A deleted
state can sweep indefinitely while keeping its trailing block unlit, and the deleted
states have density at most `2^(-r)`.
-/

namespace OMA.Lamplighter

open S_mo_436184

noncomputable section

universe u

private abbrev Lamp := Multiplicative (ZMod 2)
private abbrev Wreath := Lamp ≀ᵣ ULift.{u} (Multiplicative ℤ)

private def position (x : Wreath) : ℤ := x.right.down.toAdd
private def lamp (x : Wreath) (j : ℤ) : Lamp := x.left (ULift.up (Multiplicative.ofAdd j))

private def state (f : ℤ → Lamp) (i : ℤ) : Wreath :=
  ⟨fun j => f j.down.toAdd, ULift.up (Multiplicative.ofAdd i)⟩

@[simp] private theorem position_state (f : ℤ → Lamp) (i : ℤ) :
    position (state f i) = i := rfl

@[simp] private theorem lamp_state (f : ℤ → Lamp) (i j : ℤ) :
    lamp (state f i) j = f j := rfl

@[simp] private theorem position_mul (x y : Wreath) :
    position (x * y) = position x + position y := rfl

@[simp] private theorem lamp_mul (x y : Wreath) (j : ℤ) :
    lamp (x * y) j = lamp x j * lamp y (j - position x) := by
  change lamp x j * lamp y (-position x + j) = _
  rw [sub_eq_neg_add]

private theorem state_ext {x y : Wreath} (hp : position x = position y)
    (hl : ∀ j, lamp x j = lamp y j) : x = y := by
  apply RegularWreathProduct.ext
  · exact funext fun j => hl j.down.toAdd
  · exact congrArg (fun i => ULift.up (Multiplicative.ofAdd i)) hp

private def step (b : Lamp) : Wreath := state (fun j => if j = 0 then b else 1) 1

private def lampSubgroup : Subgroup Wreath := Subgroup.closure (Set.range step)
private abbrev Lighter := ↥lampSubgroup

private def generator (b : Lamp) : Lighter :=
  ⟨step b, Subgroup.subset_closure ⟨b, rfl⟩⟩

private def generators : Finset Lighter := by
  classical
  exact Finset.univ.image generator

private abbrev lampGraph := cayley generators

private theorem mem_generators (x : Lighter) : x ∈ generators ↔ ∃ b, generator b = x := by
  classical
  simp [generators]

private theorem generators_closure : Subgroup.closure (generators : Set Lighter) = ⊤ := by
  have hmap :
      (Subgroup.closure (generators : Set Lighter)).map lampSubgroup.subtype = lampSubgroup := by
    rw [MonoidHom.map_closure]
    change Subgroup.closure (lampSubgroup.subtype '' (generators : Set Lighter)) =
      Subgroup.closure (Set.range step)
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨b, rfl⟩ := (mem_generators y).mp hy
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨generator b, (mem_generators _).mpr ⟨b, rfl⟩, rfl⟩
  apply top_unique
  intro x _
  have hx : (x : Wreath) ∈ (Subgroup.closure (generators : Set Lighter)).map
      lampSubgroup.subtype := by rw [hmap]; exact x.property
  obtain ⟨y, hy, he⟩ := hx
  exact (Subtype.ext he : y = x) ▸ hy

private def move (i : ℤ) : Lighter := generator 1 ^ i

private theorem coe_move (i : ℤ) : (move i : Wreath) = state 1 i := by
  have h : step 1 = RegularWreathProduct.inl (ULift.up (Multiplicative.ofAdd (1 : ℤ))) := by
    apply state_ext
    · rfl
    · intro j
      simp [step, lamp, state]
  change step 1 ^ i = _
  have hi : Multiplicative.ofAdd (1 : ℤ) ^ i = Multiplicative.ofAdd i := by
    change i • (1 : ℤ) = i
    simp
  rw [h, ← map_zpow]
  change RegularWreathProduct.inl (ULift.up (Multiplicative.ofAdd (1 : ℤ) ^ i)) =
    RegularWreathProduct.inl (ULift.up (Multiplicative.ofAdd i))
  rw [hi]

@[simp] private theorem position_move (i : ℤ) : position (move i) = i := by
  rw [coe_move, position_state]

@[simp] private theorem lamp_move (i j : ℤ) : lamp (move i) j = 1 := by
  rw [coe_move, lamp_state]
  rfl

private instance : Infinite Lighter :=
  Infinite.of_injective move (by
    intro i j h
    simpa only [position_move] using congrArg (fun x : Lighter => position x) h)

@[simp] private theorem position_step (x : Lighter) (b : Lamp) :
    position (x * generator b : Lighter) = position x + 1 := by
  change position ((x : Wreath) * step b) = _
  simp [step]

private theorem lamp_step (x : Lighter) (b : Lamp) (j : ℤ) :
    lamp (x * generator b : Lighter) j = lamp x j * (if j = position x then b else 1) := by
  change lamp ((x : Wreath) * step b) j = _
  simp [step, sub_eq_zero]

private theorem adj_step (x : Lighter) (b : Lamp) : lampGraph.Adj x (x * generator b) := by
  refine ⟨?_, Or.inl ⟨generator b, (mem_generators _).mpr ⟨b, rfl⟩, rfl⟩⟩
  intro h
  have hp := congrArg (fun y : Lighter => position y) h
  simp only [position_step] at hp
  omega

private theorem adj_cases {x y : Lighter} (h : lampGraph.Adj x y) :
    (∃ b, x * generator b = y) ∨ ∃ b, y * generator b = x := by
  rcases h.2 with ⟨s, hs, hxy⟩ | ⟨s, hs, hyx⟩
  · obtain ⟨b, rfl⟩ := (mem_generators s).mp hs
    exact Or.inl ⟨b, hxy⟩
  · obtain ⟨b, rfl⟩ := (mem_generators s).mp hs
    exact Or.inr ⟨b, hyx⟩

/-- In each rightward step, the lamp at the departing position can be set independently. -/
private def sweep (f : ℤ → Lamp) (x : Lighter) : ℕ → Lighter
  | 0 => x
  | n + 1 =>
    let y := sweep f x n
    y * generator ((lamp y (position y))⁻¹ * f (position y))

private theorem adj_sweep (f : ℤ → Lamp) (x : Lighter) (n : ℕ) :
    lampGraph.Adj (sweep f x n) (sweep f x (n + 1)) :=
  adj_step _ _

@[simp] private theorem position_sweep (f : ℤ → Lamp) (x : Lighter) (n : ℕ) :
    position (sweep f x n) = position x + n := by
  induction n with
  | zero => simp [sweep]
  | succ n ih => rw [sweep, position_step, ih, Nat.cast_succ, add_assoc]

private theorem lamp_sweep (f : ℤ → Lamp) (x : Lighter) (n : ℕ) (j : ℤ) :
    lamp (sweep f x n) j =
      if position x ≤ j ∧ j < position x + n then f j else lamp x j := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep, lamp_step]
    by_cases hj : j = position (sweep f x n)
    · rw [if_pos hj, hj, mul_inv_cancel_left, if_pos (by simp)]
    · rw [if_neg hj, mul_one, ih]
      have hpos := position_sweep f x n
      have heq : (position x ≤ j ∧ j < position x + (↑(n + 1) : ℤ)) ↔
          (position x ≤ j ∧ j < position x + n) := by omega
      simp only [heq]

private def sweepWalk (f : ℤ → Lamp) (x : Lighter) :
    (n : ℕ) → lampGraph.Walk x (sweep f x n)
  | 0 => .nil
  | n + 1 => (sweepWalk f x n).concat (adj_sweep f x n)

@[simp] private theorem sweepWalk_length (f : ℤ → Lamp) (x : Lighter) (n : ℕ) :
    (sweepWalk f x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sweepWalk, ih]

@[simp] private theorem position_one : position ((1 : Lighter) : Wreath) = 0 := rfl

@[simp] private theorem lamp_one (j : ℤ) : lamp ((1 : Lighter) : Wreath) j = 1 := rfl

private theorem supported_mem (n : ℕ) (f : ℤ → Lamp)
    (hf : ∀ j : ℤ, ¬ (0 ≤ j ∧ j < n) → f j = 1) (i : ℤ) :
    state f i ∈ lampSubgroup := by
  let y := sweep f 1 n * move (i - n)
  suffices (y : Wreath) = state f i by rw [← this]; exact y.property
  apply state_ext
  · change position ((sweep f 1 n : Wreath) * move (i - n)) = _
    rw [position_mul, position_sweep, position_move, position_state, position_one]
    omega
  · intro j
    change lamp ((sweep f 1 n : Wreath) * move (i - n)) j = _
    simp only [lamp_mul, lamp_move, mul_one, lamp_sweep, lamp_state, position_one, lamp_one,
      zero_add]
    split
    · rfl
    · next hj => exact (hf j hj).symm

private def Supported (n : ℕ) (x : Lighter) : Prop :=
  ∀ j : ℤ, ¬ (0 ≤ j ∧ j < n) → lamp x j = 1

private def extendLamps {n : ℕ} (f : Fin n → Lamp) (j : ℤ) : Lamp :=
  if h : 0 ≤ j ∧ j < n then f ⟨j.toNat, by omega⟩ else 1

@[simp] private theorem extendLamps_apply {n : ℕ} (f : Fin n → Lamp) (j : Fin n) :
    extendLamps f (j.val : ℤ) = f j := by
  have hj : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < n := by omega
  rw [extendLamps, dif_pos hj]
  rfl

private def boxEmbedding (n : ℕ) : ((Fin n → Lamp) × ℤ) ↪ Lighter where
  toFun p := ⟨state (extendLamps p.1) p.2,
    supported_mem n _ (fun j hj => dif_neg hj) _⟩
  inj' := by
    intro p q h
    apply Prod.ext
    · funext j
      have e := congrArg (fun x : Lighter => lamp x (j.val : ℤ)) h
      change extendLamps p.1 (j.val : ℤ) = extendLamps q.1 (j.val : ℤ) at e
      simpa only [extendLamps_apply] using e
    · exact congrArg (fun x : Lighter => position x) h

private def lampBox (n : ℕ) (I : Finset ℤ) : Finset Lighter :=
  (Finset.univ ×ˢ I).map (boxEmbedding n)

private theorem mem_lampBox {n : ℕ} {I : Finset ℤ} {x : Lighter} :
    x ∈ lampBox n I ↔ position x ∈ I ∧ Supported n x := by
  classical
  rw [lampBox, Finset.mem_map]
  constructor
  · rintro ⟨⟨f, i⟩, hp, rfl⟩
    exact ⟨(Finset.mem_product.mp hp).2, fun j hj => dif_neg hj⟩
  · rintro ⟨hi, hf⟩
    refine ⟨(fun j => lamp x (j.val : ℤ), position x),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩, Subtype.ext (state_ext rfl ?_)⟩
    intro j
    change extendLamps (fun i : Fin n => lamp x (i.val : ℤ)) j = lamp x j
    unfold extendLamps
    split
    · next hj =>
        change lamp x (j.toNat : ℤ) = lamp x j
        rw [Int.toNat_of_nonneg hj.1]
    · next hj => exact (hf j hj).symm

@[simp] private theorem card_lamp : Fintype.card Lamp = 2 := ZMod.card 2

private theorem card_lampBox (n : ℕ) (I : Finset ℤ) :
    (lampBox n I).card = 2 ^ n * I.card := by
  classical
  simp [lampBox]

private abbrev fullBox (n : ℕ) : Finset Lighter := lampBox n (Finset.Ico (0 : ℤ) n)

private theorem mem_fullBox {n : ℕ} {x : Lighter} :
    x ∈ fullBox n ↔ (0 ≤ position x ∧ position x < n) ∧ Supported n x := by
  rw [mem_lampBox, Finset.mem_Ico]

private theorem card_fullBox (n : ℕ) : (fullBox n).card = 2 ^ n * n := by
  rw [card_lampBox]
  simp

/-- A removed vertex has a block of extinguished lamps immediately behind its cursor. -/
private def Cleared (r : ℕ) (x : Lighter) : Prop :=
  (r : ℤ) ≤ position x ∧
    ∀ j : ℤ, position x - r ≤ j → j < position x → lamp x j = 1

private def removed (n r : ℕ) : Finset Lighter := by
  classical
  exact (fullBox n).filter (Cleared r)

private def region (n r : ℕ) : Finset Lighter := by
  classical
  exact fullBox n \ removed n r

private theorem mem_removed {n r : ℕ} {x : Lighter} :
    x ∈ removed n r ↔ x ∈ fullBox n ∧ Cleared r x := by
  classical
  simp [removed]

private theorem mem_region {n r : ℕ} {x : Lighter} :
    x ∈ region n r ↔ x ∈ fullBox n ∧ ¬ Cleared r x := by
  classical
  rw [region, Finset.mem_sdiff, mem_removed]
  exact ⟨fun h => ⟨h.1, fun hc => h.2 ⟨h.1, hc⟩⟩,
    fun h => ⟨h.1, fun hc => h.2 hc.2⟩⟩

private theorem card_region_add_card_removed (n r : ℕ) :
    (region.{u} n r).card + (removed.{u} n r).card = 2 ^ n * n := by
  classical
  rw [region, Finset.card_sdiff_add_card_eq_card, card_fullBox]
  exact fun _ hx => (mem_removed.mp hx).1

private def fillLamps (r : ℕ) (x : Lighter) (f : Fin r → Lamp) (j : ℤ) : Lamp :=
  if h : position x - r ≤ j ∧ j < position x then
    f ⟨(j - (position x - r)).toNat, by omega⟩
  else lamp x j

private theorem fillLamps_at {r : ℕ} (x : Lighter) (f : Fin r → Lamp) (i : Fin r) :
    fillLamps r x f (position x - r + (i.val : ℤ)) = f i := by
  have hi : position x - r ≤ position x - r + (i.val : ℤ) ∧
      position x - r + (i.val : ℤ) < position x := by omega
  rw [fillLamps, dif_pos hi]
  apply congrArg f
  apply Fin.ext
  change (position x - r + (i.val : ℤ) - (position x - r)).toNat = i.val
  omega

/-- Refilling the cleared block injects the removed vertices times all block patterns into the
full region. -/
private theorem card_removed_mul (n r : ℕ) :
    (removed n r).card * 2 ^ r ≤ 2 ^ n * n := by
  classical
  have hout (x : ↥(removed n r)) (f : Fin r → Lamp) (j : ℤ)
      (hj : ¬ (0 ≤ j ∧ j < n)) : fillLamps r x f j = 1 := by
    obtain ⟨hx, hclear⟩ := mem_removed.mp x.property
    obtain ⟨hpos, hs⟩ := mem_fullBox.mp hx
    have hr := hclear.1
    rw [fillLamps, dif_neg (by omega)]
    exact hs j hj
  let g (p : ↥(removed n r) × (Fin r → Lamp)) : ↥(fullBox n) :=
    ⟨⟨state (fillLamps r p.1 p.2) (position (p.1 : Lighter)),
      supported_mem n _ (hout p.1 p.2) _⟩,
      mem_fullBox.mpr ⟨(mem_fullBox.mp (mem_removed.mp p.1.property).1).1, hout p.1 p.2⟩⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hp : position (a.1 : Lighter) = position (b.1 : Lighter) :=
      congrArg (fun x : ↥(fullBox n) => position (x : Lighter)) hab
    have hl (j : ℤ) : fillLamps r a.1 a.2 j = fillLamps r b.1 b.2 j :=
      congrArg (fun x : ↥(fullBox n) => lamp (x : Lighter) j) hab
    have he : (a.1 : Lighter) = b.1 := by
      apply Subtype.ext (state_ext hp ?_)
      intro j
      by_cases hj : position (a.1 : Lighter) - r ≤ j ∧ j < position (a.1 : Lighter)
      · exact ((mem_removed.mp a.1.property).2.2 j hj.1 hj.2).trans
          (((mem_removed.mp b.1.property).2.2 j (hp ▸ hj.1) (hp ▸ hj.2)).symm)
      · have hj' : ¬ (position (b.1 : Lighter) - r ≤ j ∧ j < position (b.1 : Lighter)) :=
          hp ▸ hj
        simpa only [fillLamps, dif_neg hj, dif_neg hj'] using hl j
    apply Prod.ext (Subtype.ext he)
    funext i
    have hi := hl (position (a.1 : Lighter) - r + (i.val : ℤ))
    rw [← he] at hi
    simpa only [fillLamps_at] using hi
  simpa [card_fullBox] using Fintype.card_le_of_injective g hg

private theorem sweep_keeps_cleared {r : ℕ} {x : Lighter} (hx : Cleared r x) (m : ℕ) :
    Cleared r (sweep 1 x m) := by
  obtain ⟨hp, hl⟩ := hx
  constructor
  · rw [position_sweep]
    omega
  · intro j hj hlt
    rw [position_sweep] at hj hlt
    rw [lamp_sweep]
    split
    · rfl
    · next h => exact hl j (by omega) (by omega)

private theorem inradius_region_le (n r : ℕ) (hne : (region.{u} n r).Nonempty) :
    inradius lampGraph (region.{u} n r) ≤ r := by
  classical
  unfold inradius
  apply csSup_le
  · obtain ⟨x, hx⟩ := hne
    exact ⟨0, x, hx, fun _ hy => (Nat.not_lt_zero _ hy).elim⟩
  · rintro k ⟨x, hx, hball⟩
    by_contra! h
    have hdist : lampGraph.dist x (sweep 1 x r) ≤ r := by
      simpa only [sweepWalk_length] using lampGraph.dist_le (sweepWalk 1 x r)
    apply (mem_region.mp (hball _ (hdist.trans_lt h))).2
    have hpos := (mem_fullBox.mp (mem_region.mp hx).1).1.1
    constructor
    · rw [position_sweep]
      omega
    · intro j hj hlt
      rw [position_sweep] at hj hlt
      rw [lamp_sweep, if_pos (by omega)]
      rfl

private theorem infinite_component_of_ray {A : Finset Lighter}
    (v : ↥((A : Set Lighter)ᶜ)) (p : ℕ → Lighter) (hstart : p 0 = v)
    (hout : ∀ m, p m ∉ A) (hadj : ∀ m, lampGraph.Adj (p m) (p (m + 1)))
    (hinj : Function.Injective p) :
    Set.Infinite {w : ↥((A : Set Lighter)ᶜ) |
      (lampGraph.induce ((A : Set Lighter)ᶜ)).Reachable v w} := by
  let q (m : ℕ) : ↥((A : Set Lighter)ᶜ) := ⟨p m, hout m⟩
  have hq : q 0 = v := Subtype.ext hstart
  refine Set.infinite_of_injective_forall_mem (f := q)
    (fun _ _ h => hinj (congrArg Subtype.val h)) ?_
  intro m
  change (lampGraph.induce ((A : Set Lighter)ᶜ)).Reachable v (q m)
  induction m with
  | zero => rw [hq]
  | succ m ih => exact ih.trans (SimpleGraph.induce_adj.mpr (hadj m)).reachable

private theorem sweep_injective (f : ℤ → Lamp) (x : Lighter) :
    Function.Injective (sweep f x) := by
  intro j k h
  have hpos := congrArg (fun y : Lighter => position y) h
  simp only [position_sweep] at hpos
  omega

private theorem move_add (i j : ℤ) : move (i + j) = move i * move j := zpow_add _ _ _

private theorem move_position_add (x : Lighter) (i : ℤ) :
    position (x * move i : Lighter) = position x + i := by
  change position ((x : Wreath) * move i) = _
  rw [position_mul, position_move]

/-- In the complement, one may keep moving away from the finite interval or sweep to the right
while preserving the cleared block. -/
private theorem region_complement (n r : ℕ) :
    InfiniteComplementComponents lampGraph (region n r) := by
  classical
  intro v
  let x : Lighter := v
  have hx : x ∉ region n r := v.property
  by_cases hpos : 0 ≤ position x
  · by_cases hc : Cleared r x
    · refine infinite_component_of_ray v (sweep 1 x) rfl (fun m hm => ?_)
        (adj_sweep 1 x) (sweep_injective 1 x)
      exact (mem_region.mp hm).2 (sweep_keeps_cleared hc m)
    · refine infinite_component_of_ray v (sweep (lamp x) x) rfl (fun m hm => ?_)
        (adj_sweep (lamp x) x) (sweep_injective (lamp x) x)
      obtain ⟨hpos', hs⟩ := mem_fullBox.mp (mem_region.mp hm).1
      rw [position_sweep] at hpos'
      apply hx (mem_region.mpr ⟨mem_fullBox.mpr ⟨⟨hpos, by omega⟩, ?_⟩, hc⟩)
      intro j hj
      simpa only [lamp_sweep, ite_self] using hs j hj
  · let p (m : ℕ) : Lighter := x * move (-(m : ℤ))
    have hp (m : ℕ) : position (p m) = position x - m := by
      change position (x * move (-(m : ℤ)) : Lighter) = _
      rw [move_position_add, sub_eq_add_neg]
    refine infinite_component_of_ray v p (by simp [p, move, x]) (fun m hm => ?_) ?_ ?_
    · have h := (mem_fullBox.mp (mem_region.mp hm).1).1.1
      rw [hp] at h
      omega
    · intro m
      have hmove : move 1 = generator 1 := zpow_one _
      have hsucc : -(↑(m + 1) : ℤ) + 1 = -(m : ℤ) := by omega
      have he : p (m + 1) * generator 1 = p m := by
        change (x * move (-(↑(m + 1) : ℤ))) * generator 1 = x * move (-(m : ℤ))
        rw [← hmove, mul_assoc, ← move_add, hsucc]
      rw [← he]
      exact (adj_step (p (m + 1)) 1).symm
    · intro j k h
      have hpos' := congrArg (fun y : Lighter => position y) h
      rw [hp, hp] at hpos'
      omega

private theorem supported_step_iff {n : ℕ} {x : Lighter} {b : Lamp}
    (h : 0 ≤ position x ∧ position x < n) :
    Supported n (x * generator b) ↔ Supported n x := by
  unfold Supported
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  have hj' : j ≠ position x := fun he => hj (he.symm ▸ h)
  rw [lamp_step, if_neg hj', mul_one]

private abbrev rim (n : ℕ) : Finset Lighter := lampBox n {0, (n : ℤ) - 1}

private def rimNeighbors (n : ℕ) : Finset Lighter := by
  classical
  exact (rim n ×ˢ (Finset.univ : Finset (Lamp × Bool))).image fun (x, b, d) =>
    if d then x * generator b else x * (generator b)⁻¹

private theorem mem_rimNeighbors {n : ℕ} {x y : Lighter} (hx : x ∈ fullBox n)
    (hy : y ∉ fullBox n) (hxy : lampGraph.Adj x y) : y ∈ rimNeighbors n := by
  classical
  obtain ⟨hpos, hs⟩ := mem_fullBox.mp hx
  rw [rimNeighbors, Finset.mem_image]
  rcases adj_cases hxy with ⟨b, hb⟩ | ⟨b, hb⟩
  · have hpy : position y = position x + 1 := by rw [← hb, position_step]
    have hright : position x = (n : ℤ) - 1 := by
      by_contra h
      apply hy (mem_fullBox.mpr ⟨⟨by omega, by omega⟩, ?_⟩)
      rw [← hb]
      exact (supported_step_iff hpos).mpr hs
    have hrim : x ∈ rim n := mem_lampBox.mpr ⟨by simp [hright], hs⟩
    exact ⟨(x, b, true), Finset.mem_product.mpr ⟨hrim, Finset.mem_univ _⟩,
      by simpa only [if_true] using hb⟩
  · have hpy : position x = position y + 1 := by rw [← hb, position_step]
    have hleft : position x = 0 := by
      by_contra h
      have hpy' : 0 ≤ position y ∧ position y < n := ⟨by omega, by omega⟩
      apply hy (mem_fullBox.mpr ⟨hpy', (supported_step_iff (b := b) hpy').mp ?_⟩)
      rwa [hb]
    have hrim : x ∈ rim n := mem_lampBox.mpr ⟨by simp [hleft], hs⟩
    refine ⟨(x, b, false), Finset.mem_product.mpr ⟨hrim, Finset.mem_univ _⟩, ?_⟩
    change x * (generator b)⁻¹ = y
    rw [← hb, mul_inv_cancel_right]

private theorem card_rimNeighbors_le (n : ℕ) : (rimNeighbors n).card ≤ 8 * 2 ^ n := by
  classical
  have hrim : (rim n).card ≤ 2 ^ n * 2 := by
    rw [card_lampBox]
    apply Nat.mul_le_mul_left
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hcard : (Finset.univ : Finset (Lamp × Bool)).card = 4 := by simp
  calc
    (rimNeighbors n).card ≤ (rim n ×ˢ (Finset.univ : Finset (Lamp × Bool))).card :=
      Finset.card_image_le
    _ = (rim n).card * 4 := by rw [Finset.card_product, hcard]
    _ ≤ 8 * 2 ^ n := by omega

/-- An exterior neighbor is either a removed vertex or a neighbor of an endpoint layer. -/
private theorem card_boundary_le (n r : ℕ) :
    (outerBoundary lampGraph (region.{u} n r)).ncard ≤ (removed.{u} n r).card + 8 * 2 ^ n := by
  classical
  let B := removed.{u} n r ∪ rimNeighbors n
  have hsub : outerBoundary lampGraph (region n r) ⊆ (B : Set Lighter) := by
    rintro y ⟨hy, x, hx, hxy⟩
    change y ∈ removed n r ∪ rimNeighbors n
    rw [Finset.mem_union]
    by_cases h : y ∈ fullBox n
    · refine Or.inl (mem_removed.mpr ⟨h, ?_⟩)
      by_contra hc
      exact hy (mem_region.mpr ⟨h, hc⟩)
    · exact Or.inr (mem_rimNeighbors (mem_region.mp hx).1 h hxy)
  calc
    (outerBoundary lampGraph (region n r)).ncard ≤ (B : Set Lighter).ncard :=
      Set.ncard_le_ncard hsub B.finite_toSet
    _ = B.card := Set.ncard_coe_finset _
    _ ≤ (removed n r).card + (rimNeighbors n).card := Finset.card_union_le _ _
    _ ≤ (removed n r).card + 8 * 2 ^ n := Nat.add_le_add_left (card_rimNeighbors_le n) _

private theorem exists_radius (K k : ℝ) (hK : 0 < K) :
    ∃ r : ℕ, 1 ≤ r ∧ 9 * K * (r : ℝ) ^ k + 1 < (2 : ℝ) ^ r := by
  let m := ⌈k⌉₊
  let C := 9 * K + 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hsmall := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) m
    (by norm_num : 1 < (2 : ℝ))).def (inv_pos.mpr hC)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmall
  let r := max N 1
  have hr : 1 ≤ r := le_max_right _ _
  refine ⟨r, hr, ?_⟩
  have hsmall' : (r : ℝ) ^ m ≤ C⁻¹ * (2 : ℝ) ^ r := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) ^ m),
      abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ r)] using hN r (le_max_left _ _)
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpow : (r : ℝ) ^ k ≤ (r : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr' (Nat.le_ceil _)
  have hone : 1 ≤ (r : ℝ) ^ m := one_le_pow₀ hr'
  calc
    9 * K * (r : ℝ) ^ k + 1 ≤ 9 * K * (r : ℝ) ^ m + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hpow (show 0 ≤ 9 * K by positivity)) le_rfl
    _ < C * (r : ℝ) ^ m := by dsimp [C]; nlinarith
    _ ≤ (2 : ℝ) ^ r := (le_inv_mul_iff₀ hC).mp hsmall'

private theorem bound_impossible (K k : ℝ) (hK : 0 < K) (hk : 0 < k)
    (hbound : ∀ A : Finset Lighter.{u}, A.Nonempty → InfiniteComplementComponents lampGraph A →
      (A.card : ℝ) ≤ K * (inradius lampGraph A : ℝ) ^ k *
        ((outerBoundary lampGraph A).ncard : ℝ)) : False := by
  obtain ⟨r, hr, hgap⟩ := exists_radius K k hK
  let n : ℕ := 2 ^ r
  let A := region.{u} n r
  have hn : 0 < n := by dsimp [n]; positivity
  have hd : (removed.{u} n r).card ≤ 2 ^ n := by
    have h := card_removed_mul.{u} n r
    change (removed.{u} n r).card * n ≤ 2 ^ n * n at h
    exact Nat.le_of_mul_le_mul_right h hn
  have hA : A.Nonempty := by
    have hmem : (1 : Lighter) ∈ fullBox n := by
      refine mem_fullBox.mpr ⟨?_, fun j _ => lamp_one j⟩
      rw [position_one]
      exact ⟨le_rfl, by exact_mod_cast hn⟩
    refine ⟨1, mem_region.mpr ⟨hmem, fun hc => ?_⟩⟩
    have hp := hc.1
    rw [position_one] at hp
    omega
  have hd' : ((removed.{u} n r).card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hd
  have hcount : (A.card : ℝ) + ((removed.{u} n r).card : ℝ) = (2 : ℝ) ^ n * n := by
    exact_mod_cast card_region_add_card_removed n r
  have hb : (outerBoundary lampGraph A).ncard ≤ 9 * 2 ^ n :=
    (card_boundary_le n r).trans (by omega)
  have hb' : ((outerBoundary lampGraph A).ncard : ℝ) ≤ 9 * (2 : ℝ) ^ n := by exact_mod_cast hb
  have hi : (inradius lampGraph A : ℝ) ^ k ≤ (r : ℝ) ^ k :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast inradius_region_le n r hA) hk.le
  have hupper : (A.card : ℝ) ≤ (9 * K * (r : ℝ) ^ k) * (2 : ℝ) ^ n := by
    calc
      (A.card : ℝ) ≤ K * (inradius lampGraph A : ℝ) ^ k *
          ((outerBoundary lampGraph A).ncard : ℝ) := hbound A hA (region_complement n r)
      _ ≤ K * (r : ℝ) ^ k * (9 * (2 : ℝ) ^ n) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hi hK.le) hb' (by positivity)
          (by positivity)
      _ = _ := by ring
  have hprod : (2 : ℝ) ^ n * n ≤ (2 : ℝ) ^ n * (9 * K * (r : ℝ) ^ k + 1) := by
    rw [← hcount]
    calc
      _ ≤ (9 * K * (r : ℝ) ^ k) * (2 : ℝ) ^ n + (2 : ℝ) ^ n := add_le_add hupper hd'
      _ = _ := by ring
  have hnle : (n : ℝ) ≤ 9 * K * (r : ℝ) ^ k + 1 :=
    le_of_mul_le_mul_left hprod (by positivity)
  have hcast : (n : ℝ) = (2 : ℝ) ^ r := by simp [n]
  rw [hcast] at hnle
  exact (not_lt_of_ge hnle) hgap

end
end OMA.Lamplighter

open OMA.Lamplighter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436184.main) := by
  intro h
  obtain ⟨K, k, hK, hk, hbound⟩ := h Lighter generators generators_closure
  exact bound_impossible K k hK hk hbound
