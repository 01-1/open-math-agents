import OMAStatements.S_mo_161917
import Mathlib

/-!
Opposite edges in a cubical square use the same bit. For cubical dimension,
this is Lemma 4.14 in Sergei Ovchinnikov, *Graphs and Cubes* (Springer, 2011).
Theorem 4.17 there proves additivity for Cartesian products at cutoff one.
Here the same coordinate split preserves distances up to any positive cutoff.

The one-dimensional search is related to binary Gray codes with a prescribed
minimum run length, studied by Luis Goddyn and Pavol Gvozdjak (Electronic
Journal of Combinatorics 10, 2003, R27). Ehsan's answer to the source question
(https://mathoverflow.net/a/161996) proposes the length-twice-cutoff cycle and
Gray-coded block prefixes. Their combination below gives the intermediate
exact range up to four times the cutoff.
-/
namespace ChessCode
open OMA.S_mo_161917

def Local {V I : Type*} [Fintype I] (d : V → V → ℕ) (c : ℤ) (f : V → I → Bool) : Prop :=
  Function.Injective f ∧ ∀ x y, (d x y : ℤ) ≤ c → hammingDist (f x) (f y) = d x y

def lineDist {n : ℕ} (i j : Fin n) := Nat.dist i.val j.val

def Line (n : ℕ) (c : ℤ) (k : ℕ) : Prop :=
  ∃ f : Fin n → Word k, Local lineDist c f

def Grid (m n : ℕ) (c : ℤ) (k : ℕ) : Prop :=
  ∃ f : Fin m × Fin n → Word k, Local manhattan c f

private def glue {k l : ℕ} (x : Word k) (y : Word l) : Word (k+l) :=
  Fin.addCases x y

private lemma hamGlue {k l : ℕ} (x x' : Word k) (y y' : Word l) :
    hammingDist (glue x y) (glue x' y') = hammingDist x x' + hammingDist y y' := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp [glue]

private lemma hamReindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (x y : J → Bool) :
    hammingDist (x ∘ e) (y ∘ e) = hammingDist x y := by
  simp only [hammingDist,Finset.card_filter]
  exact e.sum_comp (fun i => if x i ≠ y i then (1 : ℕ) else 0)

private lemma hamRestrict {I : Type*} [Fintype I] [DecidableEq I] (s : Finset I)
    (x y : I → Bool) (h : ∀ i ∉ s, x i = y i) :
    hammingDist (fun i : s => x i) (fun i : s => y i) = hammingDist x y := by
  classical
  simp only [hammingDist, Finset.card_filter]
  rw [← Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => if x i ≠ y i then (1 : ℕ) else 0)]
  apply Finset.sum_subset (Finset.subset_univ s)
  intro i _ hi
  simp [h i hi]

private theorem restrictLocal {V I : Type*} [Fintype I] [DecidableEq I]
    {d : V → V → ℕ} {c : ℤ} {f : V → I → Bool} (hf : Local d c f) (s : Finset I)
    (h : ∀ x y i, i ∉ s → f x i = f y i) :
    ∃ g : V → Word s.card, Local d c g := by
  classical
  let e : Fin s.card ≃ s := (Fintype.equivOfCardEq (by simp))
  let g : V → Word s.card := fun x j => f x (e j)
  refine ⟨g,?_,?_⟩
  · intro x y he
    apply hf.1
    funext i
    by_cases hi : i ∈ s
    · obtain ⟨j,hj⟩ := e.surjective (⟨i,hi⟩ : s)
      have hh := congrFun he j
      change f x (e j) = f y (e j) at hh
      simpa [hj] using hh
    · exact h x y i hi
  · intro x y hxy
    exact (hamReindex e (fun i : s => f x i) (fun i : s => f y i)).trans
      ((hamRestrict s _ _ (h x y)).trans (hf.2 x y hxy))

private theorem localPad {V : Type*} {d : V → V → ℕ} {c : ℤ} {k l : ℕ}
    {f : V → Word k} (hf : Local d c f) (h : k ≤ l) : ∃ g : V → Word l, Local d c g := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  let z : Word t := fun _ => false
  refine ⟨fun x => glue (f x) z,?_,?_⟩
  · intro x y he
    apply hf.1
    funext i
    simpa [glue] using congrFun he (i.castAdd t)
  · intro x y hh
    simpa [hamGlue] using hf.2 x y hh

private theorem gridOfLines {m n k l : ℕ} {c : ℤ} (a : Line m c k) (b : Line n c l) :
    Grid m n c (k+l) := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  refine ⟨fun p => glue (f p.1) (g p.2),?_,?_⟩
  · intro x y he
    apply Prod.ext
    · apply hf.1
      funext i
      simpa [glue] using congrFun he (i.castAdd l)
    · apply hg.1
      funext j
      simpa [glue] using congrFun he (j.natAdd k)
  · intro x y h
    change (lineDist x.1 y.1 + lineDist x.2 y.2 : ℕ) ≤ c at h
    change hammingDist (glue _ _) (glue _ _) = lineDist x.1 y.1 + lineDist x.2 y.2
    rw [hamGlue,hf.2 _ _ (by push_cast at h; omega),hg.2 _ _ (by push_cast at h; omega)]

end ChessCode

namespace ChessCode
open OMA.S_mo_161917

private theorem oneBit {I : Type*} [Fintype I] {a b : I → Bool} (h : hammingDist a b = 1)
    {i j : I} (hi : a i ≠ b i) (hj : a j ≠ b j) : i=j := by
  classical
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp h
  have f (k : I) (hk : a k ≠ b k) : k=t := by
    have hm : k ∈ Finset.univ.filter (fun i => a i ≠ b i) := by simpa using hk
    simpa [ht] using hm
  exact (f i hi).trans (f j hj).symm

private theorem distinctFlips {I : Type*} [Fintype I] {a b c : I → Bool}
    (hab : hammingDist a b=1) (hac : hammingDist a c=1) (hbc : b ≠ c)
    {i : I} (h : a i ≠ b i) : a i = c i := by
  by_contra hn
  apply hbc
  funext j
  by_cases hji : j=i
  · subst j
    cases h₁ : a i <;> cases h₂ : b i <;> cases h₃ : c i <;> simp_all
  have h₁ : a j = b j := by
    by_contra he
    exact hji (oneBit hab he h)
  have h₂ : a j = c j := by
    by_contra he
    exact hji (oneBit hac he hn)
  exact h₁.symm.trans h₂

private theorem oppositeFlips {I : Type*} [Fintype I] {a b c d : I → Bool}
    (hab : hammingDist a b=1) (hac : hammingDist a c=1)
    (hbd : hammingDist b d=1) (hcd : hammingDist c d=1)
    (hbc : b≠c) (had : a≠d) (i : I) : (a i ≠ b i ↔ c i ≠ d i) := by
  have hh {x y z w : I → Bool} (hxy : hammingDist x y=1) (hxz : hammingDist x z=1)
      (hyw : hammingDist y w=1) (hyz : y≠z) (hxw : x≠w) (he : x i ≠ y i) :
      z i ≠ w i := by
    have hx := distinctFlips hxy hxz hyz he
    have hy := distinctFlips (hxy ▸ hammingDist_comm y x : hammingDist y x=1) hyw hxw he.symm
    rwa [← hx,← hy]
  exact ⟨hh hab hac hbd hbc had,hh hcd (by rwa [hammingDist_comm]) (by rwa [hammingDist_comm])
    had.symm hbc.symm⟩

private theorem horizontalDist {m n : ℕ} (i : Fin m) (j : Fin n) :
    manhattan (i.castSucc,j) (i.succ,j) = 1 := by
  simp [manhattan,Nat.dist_eq_sub_of_le]

private theorem verticalDist {m n : ℕ} (i : Fin m) (j : Fin n) :
    manhattan (i,j.castSucc) (i,j.succ) = 1 := by
  simp [manhattan,Nat.dist_eq_sub_of_le]

private def HFlip {m n L : ℕ} (f : Fin (m+1) × Fin n → Word L)
    (i : Fin m) (j : Fin n) (t : Fin L) : Prop := f (i.castSucc,j) t ≠ f (i.succ,j) t

private def VFlip {m n L : ℕ} (f : Fin m × Fin (n+1) → Word L)
    (i : Fin m) (j : Fin n) (t : Fin L) : Prop := f (i,j.castSucc) t ≠ f (i,j.succ) t

private theorem fixedSquare {m n L : ℕ} {c : ℤ} (hc : 1 ≤ c)
    {f : Fin (m+1) × Fin (n+1) → Word L} (hf : Local manhattan c f)
    (i : Fin m) (j : Fin n) (t : Fin L) :
    (HFlip f i j.castSucc t ↔ HFlip f i j.succ t) ∧
    (VFlip f i.castSucc j t ↔ VFlip f i.succ j t) ∧
    (HFlip f i j.castSucc t → ¬ VFlip f i.castSucc j t) := by
  have hor (x : Fin (n+1)) := (hf.2 (i.castSucc,x) (i.succ,x) (by simpa [horizontalDist] using hc)).trans (horizontalDist i x)
  have ver (x : Fin (m+1)) := (hf.2 (x,j.castSucc) (x,j.succ) (by simpa [verticalDist] using hc)).trans (verticalDist x j)
  have di : i.castSucc ≠ i.succ := by intro e; have := congrArg Fin.val e; simp at this
  have hbc : f (i.succ,j.castSucc) ≠ f (i.castSucc,j.succ) := hf.1.ne (fun e => di (congrArg Prod.fst e).symm)
  have had : f (i.castSucc,j.castSucc) ≠ f (i.succ,j.succ) := hf.1.ne (fun e => di (congrArg Prod.fst e))
  exact ⟨oppositeFlips (hor _) (ver _) (ver _) (hor _) hbc had t,
    oppositeFlips (ver _) (hor _) (hor _) (ver _) hbc.symm had t,
    fun h => not_not_intro (distinctFlips (hor _) (ver _) hbc h)⟩

private theorem allHorizontal {m n L : ℕ} {c : ℤ} (hc : 1 ≤ c)
    {f : Fin (m+1) × Fin (n+1) → Word L} (hf : Local manhattan c f)
    (i : Fin m) (j : Fin (n+1)) (t : Fin L) : HFlip f i j t ↔ HFlip f i 0 t := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact (fixedSquare hc hf i j t).1.symm.trans ih

private theorem allVertical {m n L : ℕ} {c : ℤ} (hc : 1 ≤ c)
    {f : Fin (m+1) × Fin (n+1) → Word L} (hf : Local manhattan c f)
    (i : Fin (m+1)) (j : Fin n) (t : Fin L) : VFlip f i j t ↔ VFlip f 0 j t := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (fixedSquare hc hf i j t).2.1.symm.trans ih

end ChessCode

namespace ChessCode
open OMA.S_mo_161917

private theorem splitGrid {m n L : ℕ} {c : ℤ} (hc : 1 ≤ c) (h : Grid (m+1) (n+1) c L) :
    ∃ d e, d+e=L ∧ Line (m+1) c d ∧ Line (n+1) c e := by
  classical
  obtain ⟨f,hf⟩ := h
  let H : Finset (Fin L) := Finset.univ.filter fun t => ∃ i, HFlip f i 0 t
  have rowLocal : Local lineDist c (fun i : Fin (m+1) => f (i,0)) := by
    refine ⟨fun _ _ h => congrArg Prod.fst (hf.1 h),?_⟩
    intro x y hxy
    simpa [manhattan,lineDist] using hf.2 (x,0) (y,0) (by simpa [manhattan,lineDist] using hxy)
  have colLocal : Local lineDist c (fun j : Fin (n+1) => f (0,j)) := by
    refine ⟨fun _ _ h => congrArg Prod.snd (hf.1 h),?_⟩
    intro x y hxy
    simpa [manhattan,lineDist] using hf.2 (0,x) (0,y) (by simpa [manhattan,lineDist] using hxy)
  have hrow {t : Fin L} (ht : t ∉ H) (x : Fin (m+1)) : f (x,0) t = f (0,0) t := by
    induction x using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have he : ¬ HFlip f i 0 t := fun hh => ht (by simpa [H] using (show ∃ i, HFlip f i 0 t from ⟨i,hh⟩))
      exact (not_not.mp he).symm.trans ih
  have hcol {t : Fin L} (ht : t ∈ H) (y : Fin (n+1)) : f (0,y) t = f (0,0) t := by
    obtain ⟨i,hi⟩ : ∃ i, HFlip f i 0 t := by simpa [H] using ht
    induction y using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have hm := (allHorizontal hc hf i j.castSucc t).mpr hi
      have he : ¬ VFlip f 0 j t := fun h =>
        (fixedSquare hc hf i j t).2.2 hm ((allVertical hc hf i.castSucc j t).mpr h)
      exact (not_not.mp he).symm.trans ih
  refine ⟨H.card,Hᶜ.card,?_,restrictLocal rowLocal H ?_,restrictLocal colLocal Hᶜ ?_⟩
  · have hb : H.card ≤ L := by simpa using H.card_le_univ
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  · intro x y t ht
    exact (hrow ht x).trans (hrow ht y).symm
  · intro x y t ht
    have ht' : t ∈ H := by simpa using ht
    exact (hcol ht' x).trans (hcol ht' y).symm

end ChessCode

namespace ChessCode
open OMA.S_mo_161917

private theorem validTail {c : ℤ} {k : ℕ} {a : Word k} {s : List (Word k)}
    (h : validPath c (a::s)) : validPath c s := by
  refine ⟨(List.nodup_cons.mp h.1).2,?_⟩
  intro i j hh
  simpa [Fin.val_succ,Nat.dist_succ_succ] using h.2 i.succ j.succ
    (by simpa [Fin.val_succ,Nat.dist_succ_succ] using hh)

private theorem memCandidates {k : ℕ} (c : ℤ) (n : ℕ) (s : List (Word k)) :
    s ∈ lineCandidates k c n ↔ s.length=n ∧ validPath c s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => simp [lineCandidates,validPath]
    | cons a s => simp [lineCandidates]
  | succ n ih =>
    cases s with
    | nil =>
      simp [lineCandidates]
    | cons a s =>
      constructor
      · intro h
        obtain ⟨l,hl,hv⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hm,hval⟩ := Finset.mem_filter.mp hv
        obtain ⟨x,_,he⟩ := Finset.mem_image.mp hm
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        exact ⟨by simp [(ih _).mp hl],hval⟩
      · rintro ⟨hlen,hval⟩
        apply Finset.mem_biUnion.mpr
        refine ⟨s,(ih _).mpr ⟨by simpa using hlen,validTail hval⟩,Finset.mem_filter.mpr ⟨?_,hval⟩⟩
        exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

private theorem candidates_iff (n k : ℕ) (c : ℤ) :
    (lineCandidates k c n).Nonempty ↔ Line n c k := by
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨hlen,hv⟩ := (memCandidates c n s).mp hs
    subst n
    exact ⟨s.get,List.nodup_iff_injective_get.mp hv.1,hv.2⟩
  · rintro ⟨f,hf⟩
    apply Finset.nonempty_iff_ne_empty.mpr
    apply Finset.ne_empty_of_mem (a := List.ofFn f)
    refine (memCandidates c n _).mpr ⟨by simp,List.nodup_ofFn.mpr hf.1,?_⟩
    intro i j hh
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    exact hf.2 ⟨i.val,by simpa using i.isLt⟩ ⟨j.val,by simpa using j.isLt⟩ hh

private def unary {n : ℕ} (x : Fin n) : Word n := fun i => decide (i < x)

private theorem unaryDistance {n : ℕ} (x y : Fin n) :
    hammingDist (unary x) (unary y) = lineDist x y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [hammingDist_comm,this y x (le_of_not_ge hxy)]
    exact Nat.dist_comm _ _
  have hset : Finset.univ.filter (fun i => unary x i ≠ unary y i) = Finset.Ico x y := by
    ext i
    simp only [Finset.mem_Ico,unary]
    by_cases hx : i < x <;> by_cases hy : i < y <;> simp_all [not_lt] <;> omega
  rw [hammingDist,hset,Fin.card_Ico]
  exact (Nat.dist_eq_sub_of_le hxy).symm

private theorem lineUnary (n : ℕ) (c : ℤ) : Line n c n := by
  refine ⟨unary,?_,fun x y _ => unaryDistance x y⟩
  intro x y he
  have h := unaryDistance x y
  rw [he,hammingDist_self] at h
  exact Fin.ext (Nat.eq_of_dist_eq_zero h.symm)

private theorem lineMinimum_iff (n : ℕ) (c : ℤ) (k : ℕ) : lineMinimum n c ≤ k ↔ Line n c k := by
  let P (d : ℕ) := (lineCandidates (n-d) c n).Nonempty
  have h0 : P 0 := by simpa [P,candidates_iff] using lineUnary n c
  have hh : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le _) h0
  constructor
  · intro hk
    obtain ⟨f,hf⟩ := (candidates_iff n _ c).mp hh
    exact localPad hf hk
  · intro h
    change n - Nat.findGreatest P n ≤ k
    by_cases hk : k ≤ n
    · have hP : P (n-k) := by simpa [P,Nat.sub_sub_self hk,candidates_iff] using h
      have := Nat.le_findGreatest (Nat.sub_le _ _) hP
      omega
    · omega

private theorem lineCard {n k : ℕ} {c : ℤ} (h : Line n c k) : Nat.clog 2 n ≤ k := by
  obtain ⟨f,hf⟩ := h
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  simpa [Word] using Fintype.card_le_of_injective f hf.1

end ChessCode

namespace ChessCode
open OMA.S_mo_161917

private def prepend {k : ℕ} (b : Bool) (x : Word k) : Word (k+1) := Fin.cons b x

private theorem hamPrepend {k : ℕ} (a b : Bool) (x y : Word k) :
    hammingDist (prepend a x) (prepend b y) = (if a ≠ b then 1 else 0) + hammingDist x y := by
  simp only [hammingDist,Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp [prepend]

private def reflected : (k : ℕ) → List (Word k)
  | 0 => [fun _ => false]
  | k+1 => (reflected k).map (prepend false) ++ (reflected k).reverse.map (prepend true)

private lemma reflected_length (k : ℕ) : (reflected k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [reflected,ih,pow_succ,Nat.mul_two]

private lemma reflected_nodup (k : ℕ) : (reflected k).Nodup := by
  induction k with
  | zero => simp [reflected]
  | succ k ih =>
    have inj (b : Bool) : Function.Injective (@prepend k b) := by
      intro x y he
      funext j
      exact congrFun he j.succ
    rw [reflected,List.nodup_append]
    refine ⟨ih.map (inj false),(List.nodup_reverse.mpr ih).map (inj true),?_⟩
    intro a ha b hb he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact Bool.false_ne_true (congrFun he 0)

private lemma reflected_chain (k : ℕ) : (reflected k).IsChain (fun x y => hammingDist x y = 1) := by
  induction k with
  | zero => simp [reflected]
  | succ k ih =>
    rw [reflected,List.isChain_append]
    refine ⟨?_,?_,?_⟩
    · simpa [List.isChain_map,hamPrepend] using ih
    · simpa [List.isChain_map,List.isChain_reverse,hamPrepend,hammingDist_comm] using ih
    · intro x hx y hy
      simp only [List.getLast?_map] at hx
      simp only [List.head?_map,List.head?_reverse] at hy
      cases he : (reflected k).getLast? with
      | none => simp [he] at hx
      | some a =>
        have hx' : x=prepend false a := by simpa [he,eq_comm] using hx
        have hy' : y=prepend true a := by simpa [he,eq_comm] using hy
        simp [hx',hy',hamPrepend]

private lemma threeWords {I : Type*} [Fintype I] (a b c : I → Bool)
    (hab : hammingDist a b = 1) (hbc : hammingDist b c = 1) (hac : a ≠ c) :
    hammingDist a c = 2 := by
  classical
  have hb := (by rwa [hammingDist_comm] : hammingDist b a = 1)
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ a i := Function.ne_iff.mp (hammingDist_ne_zero.mp (by omega : hammingDist b a ≠ 0))
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ c j := Function.ne_iff.mp (hammingDist_ne_zero.mp (by omega : hammingDist b c ≠ 0))
  have hbi := distinctFlips hb hbc hac hi
  have hbj := distinctFlips hbc hb hac.symm hj
  have hij : i ≠ j := by intro he; subst j; exact hj hbi
  have H : ({i,j} : Finset I) ⊆ Finset.univ.filter (fun t => a t ≠ c t) := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · simpa [← hbi] using hi.symm
    · simpa [← hbj] using hj
  have h₁ : 2 ≤ hammingDist a c := by simpa [hammingDist,hij] using Finset.card_le_card H
  have h₂ := hammingDist_triangle a b c
  omega

private theorem shortLine {n k : ℕ} {c : ℤ} (hc : c ≤ 2) {f : Fin n → Word k}
    (hi : Function.Injective f)
    (he : ∀ i j : Fin n, i.val+1=j.val → hammingDist (f i) (f j)=1) : Local lineDist c f := by
  refine ⟨hi,?_⟩
  intro x y h
  wlog hxy : x.val ≤ y.val generalizing x y
  · rw [hammingDist_comm,this y x (by simpa [lineDist,Nat.dist_comm] using h) (by omega)]
    exact Nat.dist_comm _ _
  have hd : lineDist x y = y.val-x.val := Nat.dist_eq_sub_of_le hxy
  have hy : y.val=x.val ∨ y.val=x.val+1 ∨ y.val=x.val+2 := by omega
  rcases hy with hh|hh|hh
  · have e : y=x := Fin.ext hh
    simp [e,lineDist]
  · rw [he x y hh.symm,hd]
    omega
  · let z : Fin n := ⟨x.val+1,by omega⟩
    have h₁ := he x z rfl
    have h₂ := he z y (by change x.val+1+1=y.val; omega)
    have hn : x≠y := fun e => by have := congrArg Fin.val e; omega
    rw [threeWords _ _ _ h₁ h₂ (hi.ne hn),hd]
    omega

private theorem lineGray (n : ℕ) {c : ℤ} (hc : c ≤ 2) : Line n c (Nat.clog 2 n) := by
  let k := Nat.clog 2 n
  let s := reflected k
  have hn : n ≤ s.length := (reflected_length k).symm ▸ Nat.le_pow_clog (by decide : 1 < 2) n
  let f : Fin n → Word k := fun i => s[i.val]'(lt_of_lt_of_le i.isLt hn)
  refine ⟨f,shortLine hc ?_ ?_⟩
  · intro x y he
    exact Fin.ext (congrArg (fun z : Fin s.length => z.val) ((reflected_nodup k).get_inj_iff.mp he))
  · intro i j h
    have hi : i.val+1 < s.length := by omega
    have hh := (reflected_chain k).getElem i.val hi
    simpa [f,s,h] using hh

end ChessCode

namespace ChessCode
open OMA.S_mo_161917

private def flipWord {k : ℕ} (x : Word k) : Word k := fun i => !(x i)

private theorem flip_ham_sum {k : ℕ} (x y : Word k) :
    hammingDist x (flipWord y) + hammingDist x y = k := by
  simp only [hammingDist, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin k, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      change (if x i ≠ !(y i) then 1 else 0) + (if x i ≠ y i then 1 else 0) = 1
      cases x i <;> cases y i <;> decide
    _ = k := by simp

private theorem flip_ham_both {k : ℕ} (x y : Word k) :
    hammingDist (flipWord x) (flipWord y) = hammingDist x y := by
  simp [hammingDist,flipWord]

private theorem eq_flip_of_ham {k : ℕ} {x y : Word k} (h : hammingDist x y = k) :
    x = flipWord y := by
  apply eq_of_hammingDist_eq_zero
  have := flip_ham_sum x y
  omega

/-- Walk from the all-zero word along the initial segments, and then along their complements.
It traverses an isometric cycle of length twice the dimension. -/
def cycleWord {k : ℕ} (i : Fin (2*k)) : Word k :=
  if h : i.val < k then unary ⟨i.val,h⟩
  else flipWord (unary ⟨i.val-k,by have := i.isLt; omega⟩)

theorem cycleWord_distance {k : ℕ} (i j : Fin (2*k)) (hij : i.val ≤ j.val) :
    hammingDist (cycleWord i) (cycleWord j) = min (j.val-i.val) (2*k-(j.val-i.val)) := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h₁ : i.val < k <;> by_cases h₂ : j.val < k
  · rw [cycleWord, cycleWord, dif_pos h₁, dif_pos h₂, unaryDistance]
    change Nat.dist i.val j.val = _
    rw [Nat.dist_eq_sub_of_le hij]
    omega
  · rw [cycleWord, cycleWord, dif_pos h₁, dif_neg h₂]
    let x : Fin k := ⟨i.val,h₁⟩
    let y : Fin k := ⟨j.val-k,by omega⟩
    have h := flip_ham_sum (unary x) (unary y)
    rw [unaryDistance] at h
    change hammingDist (unary x) (flipWord (unary y)) + Nat.dist i.val (j.val-k) = k at h
    change hammingDist (unary x) (flipWord (unary y)) = _
    by_cases hxy : i.val ≤ j.val-k
    · rw [Nat.dist_eq_sub_of_le hxy] at h; omega
    · rw [Nat.dist_eq_sub_of_le_right (by omega)] at h; omega
  · omega
  · rw [cycleWord, cycleWord, dif_neg h₁, dif_neg h₂, flip_ham_both, unaryDistance]
    change Nat.dist (i.val-k) (j.val-k) = _
    rw [Nat.dist_eq_sub_of_le (by omega)]
    omega

theorem cycleWord_hamming {k : ℕ} (i j : Fin (2*k)) :
    hammingDist (cycleWord i) (cycleWord j) =
      min (Nat.dist i.val j.val) (2*k - Nat.dist i.val j.val) := by
  by_cases h : i.val ≤ j.val
  · simpa [Nat.dist_eq_sub_of_le h] using cycleWord_distance i j h
  · have h' : j.val ≤ i.val := by omega
    rw [hammingDist_comm, Nat.dist_eq_sub_of_le_right h']
    exact cycleWord_distance j i h'

/-- At cutoff equal to the number of bits, an injective locally isometric line can have at
most twice as many vertices as bits. All lengths up to that bound are attained. -/
theorem line_cutoff_dimension_iff {k n : ℕ} (hk : 0 < k) :
    Line n (k : ℤ) k ↔ n ≤ 2*k := by
  constructor
  · rintro ⟨f,hf⟩
    by_contra! h
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨k,by omega⟩
    let d : Fin n := ⟨2*k,by omega⟩
    have dist₁ : lineDist a b = k := by simp [a,b,lineDist,Nat.dist]
    have dist₂ : lineDist d b = k := by
      change Nat.dist (2*k) k = k
      rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
    have h₁ := eq_flip_of_ham ((hf.2 a b (by simp [dist₁])).trans dist₁)
    have h₂ := eq_flip_of_ham ((hf.2 d b (by simp [dist₂])).trans dist₂)
    have eq := congrArg Fin.val (hf.1 (h₁.trans h₂.symm))
    change 0 = 2*k at eq
    omega
  · intro hn
    let F (x : Fin n) := cycleWord (Fin.castLE hn x)
    have dist (x y : Fin n) (h : x.val ≤ y.val) :
        hammingDist (F x) (F y) = min (y.val-x.val) (2*k-(y.val-x.val)) :=
      cycleWord_distance (Fin.castLE hn x) (Fin.castLE hn y) h
    refine ⟨F,?_,?_⟩
    · intro x y h
      wlog hxy : x.val ≤ y.val generalizing x y
      · exact (this h.symm (by omega)).symm
      have hd := dist x y hxy
      rw [h,hammingDist_self] at hd
      apply Fin.ext
      have := y.isLt
      omega
    · intro x y h
      wlog hxy : x.val ≤ y.val generalizing x y
      · rw [hammingDist_comm,this y x (by simpa [lineDist,Nat.dist_comm] using h) (by omega)]
        exact Nat.dist_comm _ _
      rw [dist x y hxy]
      simp only [lineDist, Nat.dist_eq_sub_of_le hxy] at h ⊢
      omega

/-- The exact intermediate range in which the cutoff itself is the optimal dimension. -/
theorem lineMinimum_eq_cutoff_iff {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    lineMinimum n (k : ℤ) = k ↔ n ≤ 2*k := by
  have lower : k ≤ lineMinimum n (k : ℤ) := by
    obtain ⟨f,hf⟩ := (lineMinimum_iff n (k : ℤ) _).mp (le_refl _)
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨k,hkn⟩
    have ds : lineDist a b = k := by simp [a,b,lineDist,Nat.dist]
    have h := (hf.2 a b (by simp [ds])).trans ds
    have bnd := hammingDist_le_card_fintype (x := f a) (y := f b)
    simpa [h] using bnd
  rw [← line_cutoff_dimension_iff hk, ← lineMinimum_iff]
  omega

end ChessCode

namespace ChessCode
open OMA.S_mo_161917

private def cyclePhase (k : ℕ) (hk : 0<k) (s : ℕ) : Fin (2*k) :=
  ⟨s%(2*k),Nat.mod_lt _ (by omega)⟩

private theorem cycleWord_injective {k : ℕ} : Function.Injective (@cycleWord k) := by
  intro i j h
  wlog hij : i.val ≤ j.val generalizing i j
  · exact (this h.symm (by omega)).symm
  have hd := cycleWord_distance i j hij
  rw [h,hammingDist_self] at hd
  apply Fin.ext
  have := j.isLt
  omega

private theorem cycleForward {k : ℕ} (hk : 0<k) (s t : ℕ) (ht : t≤k) :
    hammingDist (cycleWord (cyclePhase k hk s)) (cycleWord (cyclePhase k hk (s+t))) = t := by
  let b := 2*k
  let r := s%b
  have hb : 0 < b := by dsimp [b]; omega
  have hr : r < b := Nat.mod_lt _ hb
  have rhs : (s+t)%b=(r+t)%b := (Nat.mod_add_mod s b t).symm
  by_cases hw : r+t<b
  · have he : (s+t)%b=r+t := rhs.trans (Nat.mod_eq_of_lt hw)
    have H : (cyclePhase k hk s).val ≤ (cyclePhase k hk (s+t)).val := by
      change r ≤ (s+t)%b
      omega
    rw [cycleWord_distance _ _ H]
    change min ((s+t)%b-r) (b-((s+t)%b-r)) = t
    dsimp [b] at *
    omega
  · have he : (s+t)%b=r+t-b := by
      rw [rhs,Nat.mod_eq_sub_mod (by omega : b ≤ r+t)]
      apply Nat.mod_eq_of_lt
      dsimp [b] at *
      omega
    have H : (cyclePhase k hk (s+t)).val ≤ (cyclePhase k hk s).val := by
      change (s+t)%b ≤ r
      dsimp [b] at *
      omega
    rw [hammingDist_comm,cycleWord_distance _ _ H]
    change min (r-(s+t)%b) (b-(r-(s+t)%b)) = t
    dsimp [b] at *
    omega

/-- Blocks of twice the cutoff share an isometric cyclic code. The Gray-coded
prefix changes at each block boundary, where the cyclic code stays put. -/
theorem line_block_bound {n k b : ℕ} (hk : 0<k) (hn : n ≤ b*(2*k)) :
    Line n (k : ℤ) (Nat.clog 2 b+k) := by
  let B := 2*k
  have hB : 0<B := by dsimp [B]; omega
  let q (x : Fin n) : Fin b := ⟨x.val/B,(Nat.div_lt_iff_lt_mul hB).mpr (x.isLt.trans_le hn)⟩
  let s (x : Fin n) := x.val-(q x).val
  obtain ⟨g,hg⟩ := lineGray b (c:=1) (by norm_num)
  let f (x : Fin n) := glue (g (q x)) (cycleWord (cyclePhase k hk (s x)))
  refine ⟨f,?_,?_⟩
  · intro x y he
    have pfx : g (q x)=g (q y) := by
      funext j
      simpa [f,glue] using congrFun he (j.castAdd k)
    have low : cycleWord (cyclePhase k hk (s x))=cycleWord (cyclePhase k hk (s y)) := by
      funext j
      simpa [f,glue] using congrFun he (j.natAdd (Nat.clog 2 b))
    have qeq : x.val/B=y.val/B := congrArg Fin.val (hg.1 pfx)
    have rem : s x%B=s y%B := congrArg Fin.val (cycleWord_injective low)
    have hsx : s x+x.val/B=x.val := Nat.sub_add_cancel (Nat.div_le_self _ _)
    have hsy : s y+x.val/B=y.val := qeq ▸ Nat.sub_add_cancel (Nat.div_le_self _ _)
    have hx := Nat.div_add_mod x.val B
    have hy := Nat.div_add_mod y.val B
    have heq : x.val%B=y.val%B := by
      rw [← hsx,← hsy,← Nat.mod_add_mod,rem,Nat.mod_add_mod]
    apply Fin.ext
    rw [qeq,heq] at hx
    omega
  · intro x y h
    wlog hxy : x.val ≤ y.val generalizing x y
    · rw [hammingDist_comm,this y x (by simpa [lineDist,Nat.dist_comm] using h) (by omega)]
      exact Nat.dist_comm _ _
    have hd : lineDist x y = y.val-x.val := Nat.dist_eq_sub_of_le hxy
    have hgap : y.val-x.val ≤ k := by omega
    have qle : (q x).val ≤ (q y).val := Nat.div_le_div_right hxy
    have qbd : (q y).val ≤ (q x).val+1 := by
      have hxB := Nat.lt_div_mul_add (a:=x.val) hB
      have hyB : y.val < (x.val/B+2)*B := by
        rw [Nat.add_mul]
        dsimp [B] at *
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hB).mpr hyB)
    have qgap : (q y).val-(q x).val ≤ y.val-x.val := by
      by_cases he : x.val=y.val
      · have eq : x=y := Fin.ext he
        simp [eq]
      · omega
    have high := hg.2 (q x) (q y) (by
      change (Nat.dist (q x).val (q y).val : ℤ) ≤ 1
      rw [Nat.dist_eq_sub_of_le qle]; omega)
    rw [show lineDist (q x) (q y) = (q y).val-(q x).val from Nat.dist_eq_sub_of_le qle] at high
    let t := (y.val-x.val)-((q y).val-(q x).val)
    have qx : (q x).val≤x.val := Nat.div_le_self _ _
    have qy : (q y).val≤y.val := Nat.div_le_self _ _
    have st : s y=s x+t := by dsimp [s,t]; omega
    have ht : t≤k := by dsimp [t]; omega
    dsimp only [f]
    rw [hamGlue,high,st,cycleForward hk _ t ht,hd]
    dsimp [t]
    omega

/-- A computable bound for large boards uses one prefix bit per doubling of the number
of blocks. -/
theorem lineMinimum_block_upper {n k : ℕ} (hk : 0<k) :
    lineMinimum n (k : ℤ) ≤ Nat.clog 2 (n ⌈/⌉ (2*k)) + k := by
  apply (lineMinimum_iff _ _ _).mpr
  apply line_block_bound hk
  rw [Nat.mul_comm]
  exact (ceilDiv_le_iff_le_mul (by omega : 0<2*k)).mp le_rfl

/-- When the cutoff covers the whole line, the endpoints require one bit for each edge.
Unary labels attain this bound. -/
theorem lineMinimum_full_cutoff (n : ℕ) {c : ℤ} (hc : (n : ℤ) ≤ c) :
    lineMinimum (n+1) c = n := by
  let s := (Finset.univ : Finset (Fin (n+1))).erase (Fin.last n)
  have hcard : s.card=n := by simp [s]
  have hu : Local lineDist c (@unary (n+1)) := by
    refine ⟨?_,fun x y _ => unaryDistance x y⟩
    intro x y he
    have h := unaryDistance x y
    rw [he,hammingDist_self] at h
    exact Fin.ext (Nat.eq_of_dist_eq_zero h.symm)
  have H := restrictLocal hu s (by
    intro x y i hi
    have e : i = Fin.last n := by simpa [s] using hi
    simp [e,unary,Fin.lt_def]; omega)
  have ub := (lineMinimum_iff (n+1) c s.card).mpr H
  rw [hcard] at ub
  obtain ⟨f,hf⟩ := (lineMinimum_iff (n+1) c _).mp (le_refl _)
  have hd : lineDist (0 : Fin (n+1)) (Fin.last n) = n := by simp [lineDist,Nat.dist]
  have h := hf.2 0 (Fin.last n) (by simpa [hd] using hc)
  have lb := hammingDist_le_card_fintype (x:=f 0) (y:=f (Fin.last n))
  rw [h,hd,Fintype.card_fin] at lb
  omega

/-- The first extra bit beyond the cutoff doubles the entire basic block. -/
theorem lineMinimum_cutoff_add_one {n k : ℕ} (hk : 0<k) (hlo : 2*k<n) (hhi : n≤4*k) :
    lineMinimum n (k : ℤ) = k+1 := by
  have H := line_block_bound (b:=2) hk (by omega : n ≤ 2*(2*k))
  have ub : lineMinimum n (k : ℤ) ≤ k+1 := by
    have h := (lineMinimum_iff _ _ _).mpr H
    simpa [show Nat.clog 2 2=1 by decide,Nat.add_comm] using h
  have lb : ¬ lineMinimum n (k : ℤ) ≤ k := fun h =>
    (by omega : ¬ n ≤ 2*k) ((line_cutoff_dimension_iff hk).mp ((lineMinimum_iff _ _ _).mp h))
  omega

private theorem axisMinimum_eq_search (n : ℕ) (hn : 0<n) (c : ℤ) (hc : 0<c) :
    axisMinimum n c = lineMinimum n c := by
  lift c to ℕ using (le_of_lt hc)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpos : 0<c := by exact_mod_cast hc
  simp only [axisMinimum,Int.toNat_natCast]
  split_ifs with h₁ h₂ h₃
  · exact (lineMinimum_full_cutoff n (by exact_mod_cast (by omega : n≤c))).symm
  · exact ((lineMinimum_eq_cutoff_iff hpos (by omega)).mpr h₂).symm
  · exact (lineMinimum_cutoff_add_one hpos (by omega) h₃).symm
  · rfl

end ChessCode

namespace ChessCode
open OMA.S_mo_161917

private theorem noCutoff (m n L : ℕ) {c : ℤ} (hc : c ≤ 0) :
    Grid m n c L ↔ Nat.clog 2 (m*n) ≤ L := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  constructor
  · rintro ⟨f,hf⟩
    simpa [Word] using Fintype.card_le_of_injective f hf.1
  · intro h
    obtain ⟨f⟩ : Nonempty ((Fin m × Fin n) ↪ Word L) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Word] using h)
    refine ⟨f,f.injective,?_⟩
    intro x y hxy
    have h₀ : manhattan x y=0 := by omega
    have h₁ : Nat.dist x.1.val y.1.val=0 := by unfold manhattan at h₀; omega
    have h₂ : Nat.dist x.2.val y.2.val=0 := by unfold manhattan at h₀; omega
    have he : x=y := Prod.ext (Fin.ext (Nat.eq_of_dist_eq_zero h₁)) (Fin.ext (Nat.eq_of_dist_eq_zero h₂))
    simp [he,manhattan]

/-- To realize the optimum, concatenate the two optimal one-dimensional codes.
For a nonpositive cutoff, a plain injection attains the cardinality bound. -/
theorem gridOptimum (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (c : ℤ) (L : ℕ) :
    Grid m n c L ↔ gridMinimum m n c ≤ L := by
  by_cases h₀ : c ≤ 0
  · simpa [gridMinimum,h₀] using noCutoff m n L h₀
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hp : 1 ≤ c := by omega
  by_cases h₂ : c ≤ 2
  · simp only [gridMinimum,if_neg h₀,if_pos h₂]
    constructor
    · intro h
      obtain ⟨d,e,rfl,hd,he⟩ := splitGrid hp h
      exact Nat.add_le_add (lineCard hd) (lineCard he)
    · intro h
      obtain ⟨g,hg⟩ := gridOfLines (lineGray (m+1) h₂) (lineGray (n+1) h₂)
      exact localPad hg h
  · simp only [gridMinimum,if_neg h₀,if_neg h₂,axisMinimum_eq_search _ (Nat.zero_lt_succ _) c (by omega)]
    constructor
    · intro h
      obtain ⟨d,e,rfl,hd,he⟩ := splitGrid hp h
      exact Nat.add_le_add ((lineMinimum_iff _ _ _).mpr hd) ((lineMinimum_iff _ _ _).mpr he)
    · intro h
      obtain ⟨g,hg⟩ := gridOfLines ((lineMinimum_iff (m+1) c _).mp le_rfl)
        ((lineMinimum_iff (n+1) c _).mp le_rfl)
      exact localPad hg h

end ChessCode

theorem OMA.solution : type_of% @OMA.S_mo_161917.main := ChessCode.gridOptimum
