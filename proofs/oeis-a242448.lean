import OMAStatements.S_oeis_a242448

-- Problem: A242448: Number of distinct linear polynomials b+c*x in row n of array generated as in Comments.
-- Upstream: formal-conjectures statements/oeis-a242448.lean:0 (declaration OMA.S_oeis_a242448.main)
-- Credit: @Medrov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Original proof and finite certificate by Medrov using Codex. The sequence and
-- conjecture are by Clark Kimberling (OEIS A242448); Lean statement by bear20252026.

namespace A242Dist

def unitSteps (d : ℤ → ℤ) : Prop :=
  ∀ t, d (t + 1) = d t + 1 ∨ d (t + 1) = d t - 1

def anchor (b : ℤ) : ℤ := 2 * b - 3 * (b % 2)

def grad (d : ℤ → ℤ) (t : ℤ) : ℤ := d (t + 1) - d t

def next (d : ℤ → ℤ) (t : ℤ) : ℤ :=
  let k := t / 4
  let r := t % 4
  if r = 0 then d (2 * k) + 1
  else if r = 3 then d (2 * k + 3) + 1
  else min (d (2 * k) + r) (d (2 * k + 3) + 3 - r) + 1

lemma next_block (d : ℤ → ℤ) (k r : ℤ) (hr : 0 ≤ r) (hr' : r < 4) :
    next d (4 * k + r) =
      if r = 0 then d (2 * k) + 1
      else if r = 3 then d (2 * k + 3) + 1
      else min (d (2 * k) + r) (d (2 * k + 3) + 3 - r) + 1 := by
  have hq : (4 * k + r) / 4 = k := by omega
  have hm : (4 * k + r) % 4 = r := by omega
  simp only [next, hq, hm]

lemma anchor_even (k : ℤ) : anchor (2 * k) = 4 * k := by
  unfold anchor
  omega

lemma anchor_odd (k : ℤ) : anchor (2 * k + 1) = 4 * k - 1 := by
  unfold anchor
  omega

lemma next_anchor (d : ℤ → ℤ) (b : ℤ) : next d (anchor b) = d b + 1 := by
  let k := b / 2
  have h : b = 2 * k ∨ b = 2 * k + 1 := by dsimp [k]; omega
  rcases h with h | h
  · rw [h, anchor_even, ← add_zero (4*k), next_block d k 0 (by decide) (by decide)]
    simp
  · rw [h, anchor_odd, show 4*k-1 = 4*(k-1)+3 by ring,
      next_block d (k-1) 3 (by decide) (by decide)]
    norm_num
    rw [show 2*(k-1)+3 = 2*k+1 by ring]

lemma triple_span (d : ℤ → ℤ) (hd : unitSteps d) (k : ℤ) :
    d (2*k+3) = d (2*k)-3 ∨ d (2*k+3) = d (2*k)-1 ∨
      d (2*k+3) = d (2*k)+1 ∨ d (2*k+3) = d (2*k)+3 := by
  have h0 := hd (2*k)
  have h1 := hd (2*k+1)
  have h2 := hd (2*k+2)
  rw [show 2*k+1+1 = 2*k+2 by ring] at h1
  rw [show 2*k+2+1 = 2*k+3 by ring] at h2
  omega

lemma sorted_gap (d : ℤ → ℤ) (hd : unitSteps d) (k r : ℤ) (h0 : 0 ≤ r) (h3 : r < 3) :
    grad (next d) (4*k+r) =
      if 2*r < d (2*k+3) - d (2*k) + 3 then 1 else -1 := by
  have h := triple_span d hd k
  rw [grad, show 4*k+r+1 = 4*k+(r+1) by ring,
    next_block d k (r+1) (by omega) (by omega),
    next_block d k r h0 (by omega)]
  interval_cases r <;> norm_num <;> split_ifs <;> omega

lemma boundary_gap (d : ℤ → ℤ) (k : ℤ) :
    grad (next d) (4*k+3) = -grad d (2*k+2) := by
  rw [grad, grad, show 4*k+3+1 = 4*(k+1)+0 by ring,
    next_block d (k+1) 0 (by decide) (by decide), next_block d k 3 (by decide) (by decide)]
  norm_num
  rw [show 2*(k+1) = 2*k+2 by ring, show 2*k+2+1 = 2*k+3 by ring]

lemma next_steps (d : ℤ → ℤ) (hd : unitSteps d) : unitSteps (next d) := by
  intro t
  let k := t / 4
  let r := t % 4
  have eqn : t = 4*k+r := by dsimp [k,r]; omega
  have h0 : 0 ≤ r := by dsimp [r]; omega
  have h4 : r < 4 := by dsimp [r]; omega
  have hg : grad (next d) t = 1 ∨ grad (next d) t = -1 := by
    rw [eqn]
    by_cases h : r < 3
    · rw [sorted_gap d hd k r h0 h]
      split <;> simp
    · rw [show r = 3 by omega, boundary_gap]
      have h2 := hd (2*k+2)
      unfold grad
      omega
  unfold grad at hg
  omega

lemma descent (d : ℤ → ℤ) (hd : unitSteps d) (t : ℤ) :
    (∃ b, anchor b = t ∧ next d t = d b + 1) ∨
      next d (t-1)+1 = next d t ∨ next d (t+1)+1 = next d t := by
  let k := t / 4
  let r := t % 4
  have eqn : t = 4*k+r := by dsimp [k,r]; omega
  have h0 : 0 ≤ r := by dsimp [r]; omega
  have h4 : r < 4 := by dsimp [r]; omega
  by_cases hz : r = 0
  · have ha : anchor (2*k) = t := by rw [anchor_even]; omega
    exact Or.inl ⟨2*k,ha,ha ▸ next_anchor d (2*k)⟩
  by_cases ht : r = 3
  · have ha : anchor (2*(k+1)+1) = t := by rw [anchor_odd]; omega
    exact Or.inl ⟨_,ha,ha ▸ next_anchor d _⟩
  right
  have hl := sorted_gap d hd k (r-1) (by omega) (by omega)
  have hr := sorted_gap d hd k r h0 (by omega)
  unfold grad at hl hr
  rw [show 4*k+(r-1)+1 = t by omega, show 4*k+(r-1) = t-1 by omega] at hl
  rw [← eqn] at hr
  split_ifs at hl hr <;> omega

lemma next_lower (d : ℤ → ℤ) (b : ℤ) (hb : ∀ t, b ≤ d t) (t : ℤ) :
    b + 1 ≤ next d t := by
  have h0 := hb (2*(t/4))
  have h3 := hb (2*(t/4)+3)
  have hr : 0 ≤ t % 4 := by omega
  have hr' : t % 4 < 4 := by omega
  dsimp only [next]
  split_ifs <;> omega

def dist : ℕ → ℤ → ℤ
  | 0, t => |t|
  | j+1, t => next (dist j) t

lemma dist_steps (j : ℕ) : unitSteps (dist j) := by
  induction j with
  | zero =>
    intro t
    change |t+1| = |t|+1 ∨ |t+1| = |t|-1
    by_cases h : 0 ≤ t
    · left
      rw [abs_of_nonneg h, abs_of_nonneg (by omega : 0 ≤ t+1)]
    · right
      rw [abs_of_nonpos (by omega : t ≤ 0), abs_of_nonpos (by omega : t+1 ≤ 0)]
      omega
  | succ j ih => exact next_steps _ ih

lemma dist_lower (j : ℕ) (t : ℤ) : (j : ℤ) ≤ dist j t := by
  induction j generalizing t with
  | zero => exact abs_nonneg t
  | succ j ih => exact next_lower (dist j) j ih t

end A242Dist

namespace A242Graph

open OMA.S_oeis_a242448 Finset

abbrev V := ℕ × ℤ
abbrev dist := A242Dist.dist
lemma dist_steps (j : ℕ) : A242Dist.unitSteps (dist j) := A242Dist.dist_steps j

def encode (v : V) : Poly :=
  if v.2 % 2 = 0 then (v.2 / 2, 2 ^ v.1) else ((3-v.2)/2, -(2 ^ v.1))

lemma encode_inj : Function.Injective encode := by
  rintro ⟨j,t⟩ ⟨k,u⟩ h
  have hp : (0 : ℤ) < 2^j := by positivity
  have hq : (0 : ℤ) < 2^k := by positivity
  simp only [encode,Prod.mk.injEq] at h ⊢
  split_ifs at h with ht hu hu <;> simp only [Prod.mk.injEq] at h
  · have hj := (pow_right_injective₀ (by decide : (0:ℤ) < 2) (by decide : (2:ℤ) ≠ 1)) h.2
    exact ⟨hj,by omega⟩
  · omega
  · omega
  · have e : (2:ℤ)^j = 2^k := by omega
    exact ⟨pow_right_injective₀ (by decide : (0:ℤ) < 2) (by decide : (2:ℤ) ≠ 1) e,by omega⟩

def Edge (u v : V) : Prop :=
  v = (u.1+1,A242Dist.anchor u.2) ∨ v = (u.1,u.2-1) ∨ v = (u.1,u.2+1)

lemma double_move (j : ℕ) (t : ℤ) :
    f1 (encode (j,t)) = encode (j+1,A242Dist.anchor t) := by
  unfold encode A242Dist.anchor f1
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq,pow_succ] <;> omega

lemma left_move (j : ℕ) (t : ℤ) :
    f2 (encode (j,t)) = if t%2=0 then encode (j,t+1) else encode (j,t-1) := by
  unfold encode f2
  dsimp only
  split_ifs <;> simp_all only [Prod.mk.injEq, neg_neg, and_true] <;> omega

lemma right_move (j : ℕ) (t : ℤ) :
    f3 (encode (j,t)) = if t%2=0 then encode (j,t-1) else encode (j,t+1) := by
  unfold encode f3
  dsimp only
  split_ifs <;> simp_all only [Prod.mk.injEq, neg_neg, and_true] <;> omega

lemma move (u : V) (p : Poly) :
    (p = f1 (encode u) ∨ p = f2 (encode u) ∨ p = f3 (encode u)) ↔
    ∃ v, Edge u v ∧ encode v = p := by
  rcases u with ⟨j,t⟩
  rw [double_move,left_move,right_move]
  unfold Edge
  dsimp only
  split_ifs <;> constructor
  all_goals first
    | rintro (rfl|rfl|rfl) <;> exact ⟨_,by simp,rfl⟩
    | rintro ⟨v,(rfl|rfl|rfl),rfl⟩ <;> simp

lemma edge_le {u v : V} (huv : Edge u v) : dist v.1 v.2 ≤ dist u.1 u.2 + 1 := by
  rcases u with ⟨j,t⟩
  rcases huv with rfl|rfl|rfl
  · exact (A242Dist.next_anchor (dist j) t).le
  · have h := dist_steps j (t-1)
    simp only [sub_add_cancel] at h
    dsimp only; omega
  · have h := dist_steps j t
    dsimp only; omega

lemma pred {v : V} (hv : 0 < dist v.1 v.2) :
    ∃ u, Edge u v ∧ dist u.1 u.2 + 1 = dist v.1 v.2 := by
  rcases v with ⟨j,t⟩
  cases j with
  | zero =>
    change 0 < |t| at hv
    by_cases ht : 0 < t
    · exact ⟨(0,t-1),Or.inr (Or.inr (by simp)),by change |t-1| + 1 = |t|; rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; omega⟩
    · refine ⟨(0,t+1),Or.inr (Or.inl (by simp)),?_⟩
      change |t+1|+1 = |t|
      rw [abs_of_nonpos (by omega)] at hv
      rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
      omega
  | succ j =>
    rcases A242Dist.descent (dist j) (dist_steps j) t with ⟨b,hb,he⟩|he|he
    · exact ⟨(j,b),Or.inl (by simp [hb]),he.symm⟩
    · exact ⟨(j+1,t-1),Or.inr (Or.inr (by simp)),he⟩
    · exact ⟨(j+1,t+1),Or.inr (Or.inl (by simp)),he⟩

lemma zero_dist (v : V) (hv : dist v.1 v.2 ≤ 0) : v = (0,0) := by
  rcases v with ⟨j,t⟩
  have h : (j:ℤ) ≤ dist j t := A242Dist.dist_lower j t
  dsimp only at hv
  have hj : j=0 := by omega
  subst j
  change |t| ≤ 0 at hv
  simp_all

def neighbors (s : Finset Poly) := (s.image f1 ∪ s.image f2) ∪ s.image f3

lemma mem_neighbors (s : Finset Poly) (p : Poly) :
    p ∈ neighbors s ↔ ∃ q ∈ s, p = f1 q ∨ p = f2 q ∨ p = f3 q := by
  simp only [neighbors,mem_union,mem_image]
  aesop

lemma rows (n : ℕ) :
    (∀ p, p ∈ (iterateStep n).1 ↔ ∃ v, encode v = p ∧ dist v.1 v.2 = (n:ℤ)) ∧
    (∀ p, p ∈ (iterateStep n).2 ∪ (iterateStep n).1 ↔ ∃ v, encode v = p ∧ dist v.1 v.2 ≤ (n:ℤ)) := by
  induction n with
  | zero =>
    have h0 : encode (0,0) = (0,1) := by decide
    have hd : dist 0 0 = 0 := by simp [dist,A242Dist.dist]
    constructor <;> intro p <;> constructor
    · intro hp
      have he : p = (0,1) := by simpa [iterateStep,init] using hp
      exact ⟨(0,0),h0.trans he.symm,hd⟩
    · rintro ⟨v,he,hv⟩
      have := zero_dist v (by simpa using hv.le)
      subst v; rw [h0] at he; subst p
      simp [iterateStep,init]
    · intro hp
      have he : p = (0,1) := by simpa [iterateStep,init] using hp
      exact ⟨(0,0),h0.trans he.symm,by simpa using hd.le⟩
    · rintro ⟨v,he,hv⟩
      have := zero_dist v (by simpa using hv)
      subst v; rw [h0] at he; subst p
      simp [iterateStep,init]
  | succ n ih =>
    let s := iterateStep n
    have hr : ∀ p, p ∈ (iterateStep (n+1)).1 ↔ ∃ v, encode v = p ∧ dist v.1 v.2 = ((n+1:ℕ):ℤ) := by
      intro p
      change p ∈ neighbors s.1 \ (s.2 ∪ s.1) ↔ _
      rw [mem_sdiff,mem_neighbors]
      constructor
      · rintro ⟨⟨q,hq,hmove⟩,hnew⟩
        obtain ⟨u,heu,hdu⟩ := (ih.1 q).mp hq
        rw [← heu] at hmove
        obtain ⟨v,he,hev⟩ := (move u p).mp hmove
        have hle := edge_le he
        refine ⟨v,hev,?_⟩
        by_contra hn
        exact hnew ((ih.2 p).mpr ⟨v,hev,by omega⟩)
      · rintro ⟨v,hev,hv⟩
        obtain ⟨u,he,hu⟩ := pred (v:=v) (by omega)
        refine ⟨⟨encode u,(ih.1 _).mpr ⟨u,rfl,by omega⟩,(move u p).mpr ⟨v,he,hev⟩⟩,?_⟩
        intro hp
        obtain ⟨w,hew,hw⟩ := (ih.2 p).mp hp
        have e := encode_inj (hew.trans hev.symm)
        subst w; omega
    refine ⟨hr,?_⟩
    intro p
    change p ∈ (s.2 ∪ s.1) ∪ (iterateStep (n+1)).1 ↔ _
    rw [mem_union,hr,ih.2]
    constructor
    · rintro (⟨v,he,hv⟩|⟨v,he,hv⟩) <;> exact ⟨v,he,by omega⟩
    · rintro ⟨v,he,hv⟩
      by_cases h : dist v.1 v.2 ≤ (n:ℤ)
      · exact Or.inl ⟨v,he,h⟩
      · exact Or.inr ⟨v,he,by omega⟩

noncomputable def layerEquiv (n : ℕ) :
    {v : V // dist v.1 v.2 = (n:ℤ)} ≃ ↥((iterateStep n).1) := by
  apply Equiv.ofBijective (fun v => ⟨encode v.1,(rows n).1 _ |>.mpr ⟨v.1,rfl,v.2⟩⟩)
  constructor
  · intro u v h
    exact Subtype.ext (encode_inj (congrArg Subtype.val h))
  · rintro ⟨p,hp⟩
    obtain ⟨v,he,hv⟩ := (rows n).1 p |>.mp hp
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩

lemma finite_level (n : ℕ) : Set.Finite {v : ℕ × ℤ | dist v.1 v.2 = (n:ℤ)} :=
  Finite.of_equiv _ (layerEquiv n).symm

lemma row_card (n : ℕ) : a242448 (n+1) = Nat.card {v : ℕ × ℤ // dist v.1 v.2 = (n:ℤ)} := by
  rw [Nat.card_congr (layerEquiv n)]
  simp [a242448,row]

end A242Graph

namespace A242Tile

open Finset

abbrev State := Fin 19

def offset (s : State) (i : Fin 6) : ℤ :=
  ![![5, 4, 3, 2, 1, 0],
    ![4, 3, 2, 1, 0, 1],
    ![3, 2, 1, 0, 1, 0],
    ![3, 2, 1, 0, 1, 2],
    ![3, 2, 1, 2, 1, 0],
    ![2, 1, 0, 1, 2, 1],
    ![2, 1, 0, 1, 2, 3],
    ![3, 2, 3, 2, 1, 0],
    ![1, 0, 1, 2, 1, 0],
    ![1, 0, 1, 2, 3, 2],
    ![2, 3, 2, 1, 0, 1],
    ![1, 2, 1, 0, 1, 0],
    ![1, 2, 1, 0, 1, 2],
    ![0, 1, 0, 1, 2, 1],
    ![0, 1, 0, 1, 2, 3],
    ![0, 1, 2, 1, 0, 1],
    ![0, 1, 2, 1, 2, 3],
    ![0, 1, 2, 3, 2, 3],
    ![0, 1, 2, 3, 4, 5]] s i

def child (s : State) (b : Bool) : State :=
  if b then ![7, 8, 8, 9, 4, 5, 6, 7, 4, 5, 8, 8, 9, 5, 6, 8, 9, 13, 14] s
  else ![2, 3, 3, 3, 10, 10, 10, 11, 15, 15, 12, 12, 12, 15, 15, 16, 16, 17, 17] s

def cost (s : State) (b : Bool) : ℤ :=
  if b then ![1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 3, 3] s
  else ![3, 2, 1, 1, 2, 1, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] s

def outputs (s : State) (q : ℤ) : ℤ :=
  (if q = offset s 0 then 1 else 0) + (if q = offset s 1 then 1 else 0)

def numerators (s : State) (i : Fin 7) : ℤ :=
  ![![0, 0, 0, 1, 3, 3, 1],
    ![0, 0, 1, 2, 1, 0, 0],
    ![0, 1, 2, 1, 0, 0, 0],
    ![0, 1, 2, 1, 0, 0, 0],
    ![0, 0, 1, 1, 1, 2, 1],
    ![0, 1, 1, 1, 2, 1, 0],
    ![0, 1, 1, 1, 2, 1, 0],
    ![0, 0, 1, 1, 1, 2, 1],
    ![1, 0, -1, 1, 1, 0, 0],
    ![1, 0, -1, 1, 1, 0, 0],
    ![0, 0, 2, 2, -1, -1, 0],
    ![0, 2, 2, -1, -1, 0, 0],
    ![0, 2, 2, -1, -1, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0],
    ![1, 1, 0, -1, -2, -1, 0],
    ![1, 1, 0, -1, -2, -1, 0],
    ![1, 1, -1, -1, 0, 0, 0],
    ![1, 1, -1, -1, 0, 0, 0]] s i

def P (s : State) (q : ℤ) : ℤ :=
  if h : 0 ≤ q ∧ q < 7 then numerators s ⟨q.toNat, by omega⟩ else 0

lemma cost_range : ∀ (s : State) (b : Bool), 0 < cost s b ∧ cost s b ≤ 3 := by decide

lemma cost_pos (s : State) (b : Bool) : 0 < cost s b := (cost_range s b).1

lemma offset_range : ∀ (s : State) (i : Fin 6), 0 ≤ offset s i ∧ offset s i ≤ 5 := by decide

lemma P_neg (s : State) (q : ℤ) (h : q < 0) : P s q = 0 := by
  simp [P, show ¬ 0 ≤ q by omega]

lemma P_above (s : State) (q : ℤ) (h : 6 < q) : P s q = 0 := by
  simp [P, show ¬ q < 7 by omega]

lemma outputs_neg (s : State) (q : ℤ) (h : q < 0) : outputs s q = 0 := by
  have h₀ := (offset_range s 0).1
  have h₁ := (offset_range s 1).1
  simp [outputs, show q ≠ offset s 0 by omega, show q ≠ offset s 1 by omega]

lemma outputs_above (s : State) (q : ℤ) (h : 5 < q) : outputs s q = 0 := by
  have h₀ := (offset_range s 0).2
  have h₁ := (offset_range s 1).2
  simp [outputs, show q ≠ offset s 0 by omega, show q ≠ offset s 1 by omega]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
lemma P_finite : ∀ (s : State) (i : Fin 10),
    P s (i : ℕ) = outputs s i - outputs s (i-1) - outputs s (i-2)
      + P (child s false) (i - cost s false) + P (child s true) (i - cost s true) := by
  decide

lemma P_eq (s : State) (q : ℤ) :
    P s q = outputs s q - outputs s (q-1) - outputs s (q-2)
      + P (child s false) (q-cost s false) + P (child s true) (q-cost s true) := by
  have hl := cost_range s false
  have hr := cost_range s true
  rcases lt_or_ge q 0 with hn | hn
  · rw [P_neg _ _ hn, outputs_neg _ _ hn, outputs_neg _ _ (by omega),
      outputs_neg _ _ (by omega), P_neg _ _ (by omega), P_neg _ _ (by omega)]
    norm_num
  rcases lt_or_ge q 10 with hh | hh
  · let i : Fin 10 := ⟨q.toNat, by omega⟩
    have he : ((i : ℕ) : ℤ) = q := by dsimp [i]; omega
    simpa only [he] using P_finite s i
  · rw [P_above _ _ (by omega), outputs_above _ _ (by omega), outputs_above _ _ (by omega),
      outputs_above _ _ (by omega), P_above _ _ (by omega), P_above _ _ (by omega)]
    norm_num

def rays (n : ℕ) : ℤ := ∑ k ∈ range (n+1),
  (P 18 ((n : ℤ) - 2 * (k : ℤ)) + P 0 ((n : ℤ) - 1 - 2 * (k : ℤ)))

lemma rays_step (n : ℕ) : rays (n+2) = rays n + P 18 ((n : ℤ)+2) + P 0 ((n : ℤ)+1) := by
  unfold rays
  rw [sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one]
  have he (k : ℕ) : (n:ℤ)+2-2*((k:ℤ)+1) = n-2*(k:ℤ) := by ring
  have hf (k : ℕ) : (n:ℤ)+2-1-2*((k:ℤ)+1) = n-1-2*(k:ℤ) := by ring
  simp_rw [he, hf]
  rw [show n+2 = (n+1)+1 by omega, sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [P_neg 18 _ (by omega), P_neg 0 _ (by omega), show (n:ℤ)+2-1=n+1 by ring]
  ring

lemma root_increments (n : ℕ) (hn : 4 ≤ n) :
    P 18 ((n:ℤ)+2) + P 0 ((n:ℤ)+1) + P 1 ((n:ℤ)+2) + P 6 ((n:ℤ)+2)
      = P 1 n + P 6 n := by
  by_cases hh : n ≤ 6
  · interval_cases n <;> decide
  · rw [P_above _ _ (by omega), P_above _ _ (by omega), P_above _ _ (by omega),
      P_above _ _ (by omega), P_above _ _ (by omega), P_above _ _ (by omega)]
    norm_num

lemma roots_total (n : ℕ) (hn : 4 ≤ n) : rays n + P 1 n + P 6 n = 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hh : n ≤ 5
    · interval_cases n <;> decide
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    have a := ih k (by omega) (by omega)
    have b := root_increments k (by omega)
    rw [rays_step]
    push_cast
    linarith

def rootState (k : ℤ) : State :=
  if 0 ≤ k then 18 else if k = -1 then 6 else if k = -2 then 1 else 0

def rootBase (k : ℤ) : ℤ :=
  if 0 ≤ k then 2*k else if -2 ≤ k then 0 else -2*k-5

def Tile (d : ℤ → ℤ) (k : ℤ) (s : State) (h : ℤ) : Prop :=
  ∀ i : Fin 6, d (2*k+(i : ℕ)) = h + offset s i

lemma root_Tile (k : ℤ) : Tile (fun t => |t|) k (rootState k) (rootBase k) := by
  by_cases h : 0 ≤ k
  · intro i
    change |2*k+(i : ℕ)| = _
    rw [rootState, if_pos h, rootBase, if_pos h, abs_of_nonneg (by omega)]
    have ho : ∀ i : Fin 6, offset 18 i = (i : ℕ) := by decide
    rw [ho]
  by_cases h1 : k = -1
  · subst k
    unfold Tile
    decide
  by_cases h2 : k = -2
  · subst k
    unfold Tile
    decide
  have hk : k ≤ -3 := by omega
  intro i
  change |2*k+(i : ℕ)| = _
  have h3 : ¬ -2 ≤ k := by omega
  rw [rootState, if_neg h, if_neg h1, if_neg h2, rootBase, if_neg h, if_neg h3,
    abs_of_nonpos (by have := i.isLt; omega)]
  have ho : ∀ i : Fin 6, offset 0 i = 5 - ((i : ℕ) : ℤ) := by decide
  rw [ho]
  ring

end A242Tile

namespace A242Tile

def along (a b r : ℤ) : ℤ :=
  if r = 0 then a+1 else if r = 3 then b+1 else min (a+r) (b+3-r) + 1

lemma along_add (h a b r : ℤ) :
    along (h+a) (h+b) r = h + along a b r := by
  unfold along
  split_ifs <;> omega

lemma next_along (d : ℤ → ℤ) (k r : ℤ) (hr : 0 ≤ r) (hr' : r < 4) :
    A242Dist.next d (4*k+r) = along (d (2*k)) (d (2*k+3)) r :=
  A242Dist.next_block d k r hr hr'

def nextOffset (s : State) (i : Fin 8) : ℤ :=
  if (i:ℕ) < 4 then along (offset s 0) (offset s 3) (i:ℕ)
  else along (offset s 2) (offset s 5) ((i:ℕ)-4 : ℤ)

def childIndex (b : Bool) (i : Fin 6) : Fin 8 :=
  ⟨(if b then 2 else 0) + (i : ℕ), by have := i.isLt; cases b <;> simp <;> omega⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
lemma offset_transition : ∀ (s : State) (b : Bool) (i : Fin 6),
    nextOffset s (childIndex b i) = cost s b + offset (child s b) i := by decide

lemma tile_block (d : ℤ → ℤ) (k : ℤ) (s : State) (h : ℤ) (ht : Tile d k s h)
    (i : Fin 8) : A242Dist.next d (4*k+(i:ℕ)) = h + nextOffset s i := by
  have h0 := ht 0
  have h2 := ht 2
  have h3 := ht 3
  have h5 := ht 5
  norm_num at h0 h2 h3 h5
  have hi := i.isLt
  by_cases hh : (i:ℕ) < 4
  · rw [nextOffset, if_pos hh, next_along d k _ (by omega) (by omega),
      h0, h3, along_add]
  · rw [nextOffset, if_neg hh,
      show 4*k+(i:ℕ) = 4*(k+1)+((i:ℕ)-4 : ℤ) by ring,
      next_along d (k+1) _ (by omega) (by omega),
      show 2*(k+1) = 2*k+2 by ring, show 2*k+2+3=2*k+5 by ring,
      h2, h5, along_add]

lemma tile_even (d : ℤ → ℤ) (k : ℤ) (s : State) (h : ℤ) (ht : Tile d k s h) :
    Tile (A242Dist.next d) (2*k) (child s false) (h+cost s false) := by
  intro i
  rw [show 2*(2*k)+(i:ℕ) = 4*k+((childIndex false i : Fin 8):ℕ) by simp [childIndex]; ring,
      tile_block d k s h ht, offset_transition]
  ring

lemma tile_odd (d : ℤ → ℤ) (k : ℤ) (s : State) (h : ℤ) (ht : Tile d k s h) :
    Tile (A242Dist.next d) (2*k+1) (child s true) (h+cost s true) := by
  intro i
  rw [show 2*(2*k+1)+(i:ℕ) = 4*k+((childIndex true i : Fin 8):ℕ) by simp [childIndex]; ring,
      tile_block d k s h ht, offset_transition]
  ring

end A242Tile

namespace A242Roots

open Finset

lemma split_root (n : ℕ) (F : ℤ → ℤ) (R L : ℕ → ℤ)
    (hR : ∀ k : ℕ, F k = R k) (hL : ∀ k : ℕ, F (-3-(k:ℤ)) = L k)
    (zr : ∀ k, n < k → R k = 0) (zl : ∀ k, n < k → L k = 0) :
    (∑ᶠ k : ℤ, F k) = (∑ k ∈ range (n+1), (R k+L k)) + F (-2) + F (-1) := by
  classical
  let A := (range (n+1)).image (fun k : ℕ => (k:ℤ))
  let B := (range (n+1)).image (fun k : ℕ => -3-(k:ℤ))
  have ma (k : ℤ) : k ∈ A ↔ 0 ≤ k ∧ k ≤ n := by
    simp only [A,mem_image,mem_range]
    constructor
    · rintro ⟨t,ht,rfl⟩
      omega
    · intro h
      exact ⟨k.toNat,by omega,by omega⟩
  have mb (k : ℤ) : k ∈ B ↔ -(n:ℤ)-3 ≤ k ∧ k ≤ -3 := by
    simp only [B,mem_image,mem_range]
    constructor
    · rintro ⟨t,ht,rfl⟩
      omega
    · intro h
      exact ⟨(-3-k).toNat,by omega,by omega⟩
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hk hl
    have := ma k |>.mp hk
    have := mb k |>.mp hl
    omega
  have tm : (-2:ℤ) ∉ A ∪ B := by simp only [mem_union,ma,mb]; omega
  have to' : (-1:ℤ) ∉ insert (-2) (A ∪ B) := by simp only [mem_insert,mem_union,ma,mb]; omega
  have hs : Function.support F ⊆ ↑(insert (-1) (insert (-2) (A ∪ B))) := by
    intro k hk
    change F k ≠ 0 at hk
    simp only [coe_insert,Set.mem_insert_iff,coe_union,Set.mem_union,mem_coe,ma,mb]
    by_contra h
    by_cases hpos : 0 ≤ k
    · have hh := zr k.toNat (by omega)
      exact hk (by simpa [Int.toNat_of_nonneg hpos] using (hR k.toNat).trans hh)
    · have hneg : k = -3 - ((-3-k).toNat:ℤ) := by omega
      exact hk (hneg ▸ (hL (-3-k).toNat).trans (zl _ (by omega)))
  rw [finsum_eq_sum_of_support_subset _ hs, sum_insert to', sum_insert tm,
    sum_union hdis, sum_add_distrib]
  have sa : ∑ k ∈ A, F k = ∑ k ∈ range (n+1), R k := by
    unfold A
    rw [sum_image (by intro x hx y hy e; dsimp only at e; exact_mod_cast e)]
    simp_rw [hR]
  have sb : ∑ k ∈ B, F k = ∑ k ∈ range (n+1), L k := by
    unfold B
    rw [sum_image (by intro x hx y hy e; dsimp only at e; omega)]
    simp_rw [hL]
  rw [sa,sb]
  ring

end A242Roots

namespace A242Roots
open A242Tile

lemma root_finsum (n : ℕ) :
    (∑ᶠ k : ℤ, P (rootState k) ((n:ℤ)-rootBase k)) = rays n + P 1 n + P 6 n := by
  let F (k : ℤ) := P (rootState k) ((n:ℤ)-rootBase k)
  let R (k : ℕ) := P 18 ((n:ℤ)-2*(k:ℤ))
  let L (k : ℕ) := P 0 ((n:ℤ)-1-2*(k:ℤ))
  have hR (k : ℕ) : F k = R k := by simp [F, R, rootState, rootBase]
  have hL (k : ℕ) : F (-3-(k:ℤ)) = L k := by
    have h : ¬0 ≤ -3-(k:ℤ) := by omega
    have h1 : (-3-(k:ℤ)) ≠ -1 := by omega
    have h2 : (-3-(k:ℤ)) ≠ -2 := by omega
    have h3 : ¬(-2 ≤ -3-(k:ℤ)) := by omega
    simp only [F,L,rootState,rootBase,if_neg h,if_neg h1,if_neg h2,if_neg h3]
    congr 1; ring
  have h0 := split_root n F R L hR hL (fun k hk => P_neg _ _ (by omega))
    (fun k hk => P_neg _ _ (by omega))
  simpa [F,R,L,rays,rootState,rootBase] using h0

end A242Roots

namespace A242Forest

open Function Set Finset

abbrev V := ℕ × ℤ

def shift (v : V) : V := (v.1+1,v.2)
def atRoot (k : ℤ) : V := (0,k)
def part (e : ℤ) (v : V) : V := (v.1,2*v.2+e)

lemma shift_inj : Injective shift := by
  rintro ⟨j,k⟩ ⟨l,t⟩ he
  simp [shift] at he
  exact Prod.ext he.1 he.2

lemma root_inj : Injective atRoot := fun _ _ e => congrArg Prod.snd e

lemma part_inj (e : ℤ) : Injective (part e) := by
  rintro ⟨j,k⟩ ⟨l,t⟩ he
  simp [part] at he
  exact Prod.ext he.1 he.2

lemma split_indices {α β γ : Type*} (f : γ → ℤ) (hf : HasFiniteSupport f)
    (g : α → γ) (h : β → γ) (hg : Injective g) (hh : Injective h)
    (hd : ∀ a b, g a ≠ h b) (hc : ∀ c, (∃ a, g a = c) ∨ ∃ b, h b = c) :
    (∑ᶠ c, f c) = (∑ᶠ a, f (g a)) + ∑ᶠ b, f (h b) := by
  have eq : Set.range g ∪ Set.range h = univ := by ext c; simp only [mem_univ, iff_true]; exact hc c
  have dis : Disjoint (Set.range g) (Set.range h) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a,rfl⟩ ⟨b,he⟩
    exact hd a b he.symm
  rw [← finsum_mem_univ f, ← eq, finsum_mem_union' dis (hf.inter_of_right _) (hf.inter_of_right _),
    finsum_mem_range hg, finsum_mem_range hh]

lemma split_depth (f : V → ℤ) (hf : HasFiniteSupport f) :
    (∑ᶠ v, f v) = (∑ᶠ k, f (atRoot k)) + ∑ᶠ v, f (shift v) := by
  apply split_indices f hf atRoot shift root_inj shift_inj
  · rintro k ⟨j,t⟩ he
    simp [atRoot,shift] at he
  · rintro ⟨j,k⟩
    cases j with
    | zero => exact Or.inl ⟨k,rfl⟩
    | succ j => exact Or.inr ⟨(j,k),rfl⟩

lemma split_parts (f : V → ℤ) (hf : HasFiniteSupport f) :
    (∑ᶠ v, f v) = (∑ᶠ v, f (part 0 v)) + ∑ᶠ v, f (part 1 v) := by
  apply split_indices f hf _ _ (part_inj 0) (part_inj 1)
  · rintro ⟨j,k⟩ ⟨l,t⟩ he
    have h : 2*k+0 = 2*t+1 := congrArg Prod.snd he
    omega
  · rintro ⟨j,k⟩
    rcases (show 2*(k/2)+0=k ∨ 2*(k/2)+1=k by omega) with h|h
    · exact Or.inl ⟨(j,k/2),Prod.ext rfl h⟩
    · exact Or.inr ⟨(j,k/2),Prod.ext rfl h⟩

def pairOutput (f : V → ℤ) (v : V) := f (part 0 v) + f (part 1 v)

lemma paired_support {f : V → ℤ} (hf : HasFiniteSupport f) : HasFiniteSupport (pairOutput f) :=
  (hf.comp_of_injective (part_inj 0)).fun_add (hf.comp_of_injective (part_inj 1))

lemma paired_sum {f : V → ℤ} (hf : HasFiniteSupport f) :
    (∑ᶠ v, pairOutput f v) = ∑ᶠ v, f v := by
  unfold pairOutput
  exact (finsum_add_distrib (hf.comp_of_injective (part_inj 0)) (hf.comp_of_injective (part_inj 1))).trans (split_parts f hf).symm

lemma telescope (w a b c : V → ℤ) (hw : HasFiniteSupport w)
    (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (hc : HasFiniteSupport c)
    (hl : ∀ v, w v = pairOutput a v - pairOutput b v - pairOutput c v +
       w (shift (part 0 v)) + w (shift (part 1 v))) :
    (∑ᶠ k, w (atRoot k)) = (∑ᶠ v, a v) - (∑ᶠ v, b v) - ∑ᶠ v, c v := by
  let up : V → ℤ := fun v => w (shift v)
  have hup : HasFiniteSupport up := hw.comp_of_injective shift_inj
  have hE : (∑ᶠ v, w v) = ∑ᶠ v,
      ((pairOutput a v - pairOutput b v - pairOutput c v) + pairOutput up v) := by
    congr 1
    funext v
    simpa only [pairOutput, up, add_assoc] using hl v
  rw [finsum_add_distrib (((paired_support ha).fun_sub (paired_support hb)).fun_sub (paired_support hc))
    (paired_support hup), finsum_sub_distrib ((paired_support ha).fun_sub (paired_support hb)) (paired_support hc),
    finsum_sub_distrib (paired_support ha) (paired_support hb), paired_sum ha,
    paired_sum hb,paired_sum hc,paired_sum hup] at hE
  have hs := split_depth w hw
  dsimp [up] at hE
  linarith

def mark (d : V → ℤ) (q : ℤ) (v : V) : ℤ := if d v=q then 1 else 0

lemma mark_support (d : V → ℤ) (q : ℤ) :
    Function.support (mark d q) = {v | d v=q} := by ext v; simp [Function.mem_support,mark]

lemma mark_sum (d : V → ℤ) (n : ℕ) (hf : {v | d v = (n:ℤ)}.Finite) :
    (∑ᶠ v, mark d n v) = (Nat.card {v : V // d v = (n:ℤ)} : ℤ) := by
  classical
  let S := {v | d v = (n:ℤ)}
  change _ = (Nat.card S : ℤ)
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hf, finsum_eq_sum_of_support_subset _ (s:=hf.toFinset)]
  · calc
      _ = ∑ _v ∈ hf.toFinset, (1 : ℤ) := by
        apply sum_congr rfl
        intro v hv
        exact if_pos (hf.mem_toFinset.mp hv)
      _ = _ := by simp
  · rw [mark_support,Set.Finite.coe_toFinset]

lemma finite_ball (d : V → ℤ) (hd : ∀ v, 0 ≤ d v)
    (hfinite : ∀ n : ℕ, {v | d v = (n:ℤ)}.Finite) (q : ℤ) :
    {v | d v ≤ q}.Finite := by
  have hu := (range (q.toNat+1)).finite_toSet.biUnion
    (t := fun n : ℕ => {v : V | d v = (n:ℤ)}) (fun n _ => hfinite n)
  refine hu.subset ?_
  intro v hv
  change d v ≤ q at hv
  have hv0 := hd v
  refine Set.mem_iUnion.mpr ⟨(d v).toNat, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · simp only [Finset.mem_coe,Finset.mem_range]
    omega
  · change d v = _
    omega

end A242Forest

namespace A242Forest

open Function A242Tile

def tileAt : ℕ → ℤ → State × ℤ
  | 0, k => (rootState k,rootBase k)
  | j+1, k =>
    let t := tileAt j (k/2)
    let b := decide (k % 2 = 1)
    (child t.1 b,t.2 + cost t.1 b)

lemma tile_even (j : ℕ) (k : ℤ) : tileAt (j+1) (2*k) =
    (child (tileAt j k).1 false,(tileAt j k).2 + cost (tileAt j k).1 false) := by
  rw [tileAt, show 2*k/2 = k by omega, show 2*k%2 = 0 by omega]
  rfl

lemma tile_odd (j : ℕ) (k : ℤ) : tileAt (j+1) (2*k+1) =
    (child (tileAt j k).1 true,(tileAt j k).2 + cost (tileAt j k).1 true) := by
  rw [tileAt, show (2*k+1)/2 = k by omega, show (2*k+1)%2 = 1 by omega]
  rfl

def validTiles : Prop := ∀ j k, Tile (A242Dist.dist j) k (tileAt j k).1 (tileAt j k).2

lemma valid_of_children
    (hl : ∀ (j : ℕ) (k : ℤ) (s : State) (h : ℤ), Tile (A242Dist.dist j) k s h →
      Tile (A242Dist.dist (j+1)) (2*k) (child s false) (h+cost s false))
    (hr : ∀ (j : ℕ) (k : ℤ) (s : State) (h : ℤ), Tile (A242Dist.dist j) k s h →
      Tile (A242Dist.dist (j+1)) (2*k+1) (child s true) (h+cost s true)) : validTiles := by
  intro j
  induction j with
  | zero => exact root_Tile
  | succ j ih =>
    intro k
    rcases (show ∃ t, k=2*t ∨ k=2*t+1 from ⟨k/2, by omega⟩) with ⟨t,he|he⟩
    · subst k
      rw [tile_even]
      exact hl j t _ _ (ih t)
    · subst k
      rw [tile_odd]
      exact hr j t _ _ (ih t)

def dval (v : V) := A242Dist.dist v.1 v.2
def weight (q : ℤ) (v : V) := P (tileAt v.1 v.2).1 (q - (tileAt v.1 v.2).2)

lemma dfinite (n : ℕ) : Set.Finite {v | dval v = (n:ℤ)} := A242Graph.finite_level n

lemma finite_below (q : ℤ) : Set.Finite {v | dval v ≤ q} := by
  apply finite_ball dval _ dfinite
  intro v
  exact le_trans (Int.natCast_nonneg _) (A242Dist.dist_lower v.1 v.2)

lemma marks_finite (q : ℤ) : HasFiniteSupport (mark dval q) := by
  unfold HasFiniteSupport
  rw [mark_support]
  exact (finite_below q).subset fun _ he => le_of_eq he

lemma first_two (ht : validTiles) (v : V) :
    dval (part 0 v) = (tileAt v.1 v.2).2 + offset (tileAt v.1 v.2).1 0 ∧
    dval (part 1 v) = (tileAt v.1 v.2).2 + offset (tileAt v.1 v.2).1 1 := by
  exact ⟨ht v.1 v.2 0,ht v.1 v.2 1⟩

lemma weights_finite (ht : validTiles) (q : ℤ) : HasFiniteSupport (weight q) := by
  have bound := (finite_below (q+5)).preimage (part_inj 0).injOn
  refine bound.subset ?_
  intro v hv
  have hh : ¬q-(tileAt v.1 v.2).2 < 0 := by
    intro hh
    exact hv (P_neg _ _ hh)
  change dval (part 0 v) ≤ q+5
  have h₀ := (first_two ht v).1
  have h₁ := (offset_range (tileAt v.1 v.2).1 0).2
  omega

lemma tile_output (ht : validTiles) (v : V) (q : ℤ) :
    outputs (tileAt v.1 v.2).1 (q-(tileAt v.1 v.2).2) = pairOutput (mark dval q) v := by
  obtain ⟨h₀,h₁⟩ := first_two ht v
  simp only [outputs,pairOutput,mark,h₀,h₁]
  have e (a b : ℤ) : q-a=b ↔ a+b=q := by omega
  simp only [e]

lemma conservation (ht : validTiles) (q : ℤ) (v : V) :
    weight q v = pairOutput (mark dval q) v - pairOutput (mark dval (q-1)) v -
      pairOutput (mark dval (q-2)) v +
      weight q (shift (part 0 v)) + weight q (shift (part 1 v)) := by
  rcases v with ⟨j,k⟩
  rw [← tile_output ht, ← tile_output ht, ← tile_output ht]
  simp only [weight,shift,part,add_zero,tile_even,tile_odd]
  have he := P_eq (tileAt j k).1 (q-(tileAt j k).2)
  simpa only [sub_add_eq_sub_sub,sub_right_comm] using he

lemma root_defect (ht : validTiles) (n : ℕ) :
    (∑ᶠ k : ℤ, P (rootState k) (((n+2:ℕ):ℤ)-rootBase k)) =
    (OMA.S_oeis_a242448.a242448 (n+3) : ℤ) -
    OMA.S_oeis_a242448.a242448 (n+2) - OMA.S_oeis_a242448.a242448 (n+1) := by
  let q : ℤ := (n+2:ℕ)
  have he := telescope (weight q) (mark dval q) (mark dval (q-1)) (mark dval (q-2))
    (weights_finite ht q) (marks_finite q) (marks_finite _) (marks_finite _) (conservation ht q)
  have eq₁ : q-1 = ((n+1:ℕ):ℤ) := by dsimp [q]; omega
  have eq₂ : q-2 = (n:ℤ) := by dsimp [q]; omega
  rw [eq₁,eq₂] at he
  change _ = (∑ᶠ v,mark dval ((n+2:ℕ):ℤ) v) - _ - _ at he
  rw [mark_sum _ (n+2) (dfinite _),mark_sum _ (n+1) (dfinite _),mark_sum _ n (dfinite _)] at he
  rw [A242Graph.row_card (n+2), A242Graph.row_card (n+1), A242Graph.row_card n]
  exact he

lemma goal_of_roots (ht : validTiles)
    (hroots : ∀ n : ℕ, 4 ≤ n → (∑ᶠ k : ℤ, P (rootState k) ((n:ℤ)-rootBase k)) = 4) :
    ∀ n : ℕ, 6 ≤ n → OMA.S_oeis_a242448.a242448 n =
      2*OMA.S_oeis_a242448.a242448 (n-1) - OMA.S_oeis_a242448.a242448 (n-3) := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n=k+6 := ⟨n-6, by omega⟩
  have h := root_defect ht (k+3)
  have h' := root_defect ht (k+2)
  rw [hroots _ (by omega)] at h h'
  simp only [Nat.add_assoc] at h h'
  norm_num at h h'
  rw [show k+6-1=k+5 by omega,show k+6-3=k+3 by omega]
  omega

end A242Forest

theorem OMA.solution : type_of% @OMA.S_oeis_a242448.main := by
  apply A242Forest.goal_of_roots
  · apply A242Forest.valid_of_children
    · intro j k s h ht
      exact A242Tile.tile_even (A242Dist.dist j) k s h ht
    · intro j k s h ht
      exact A242Tile.tile_odd (A242Dist.dist j) k s h ht
  · intro n hn
    rw [A242Roots.root_finsum, A242Tile.roots_total n hn]
