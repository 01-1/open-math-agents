import OMAStatements.S_mo_355705
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq

/-!
# The two central minima in Question 1 of MO-355705

For every n ≥ 2 the minima at global dimensions n−1 and n are respectively
2n−1 and 2n+1. The decreasing comparison printed in Question 1 includes
i=n−1, and consequently fails for every n, starting with 3 < 5 for n=2.
The source's n=8 data already exhibit the overlap. The likely intended
valley conjecture (decreasing only for i<n−1) is consistent with this result.

In Kupisch coordinates, projective lengths are positive and at most one per
period equals one, giving the universal lower bound 2n−1. A length-one
projective cuts the cycle into a line and all simple resolutions terminate
within n−1 steps. Otherwise all lengths are ≥2. The constant series of twos
has infinite global dimension, so degree n requires a total length ≥2n+1.
Both bounds are attained by giving n−1 vertices length two and the last
vertex length one or three, respectively. The syzygy advances along the
string of twos; its remaining projective dimension at the last vertex is
zero or one. This file checks the exact degrees as well as both lower bounds.

Original question: https://mathoverflow.net/questions/355705 (Mare).
-/
open OMA.S_mo_355705
open scoped BigOperators

namespace Peak355

def Deck (n : ℕ) (f : ℤ → ℤ) := ∀ t q : ℤ, f (t+q*n)=f t+q*n

theorem deck_of {n : ℕ} {f : ℤ → ℤ} (h : ∀ t, f (t+n)=f t+n) : Deck n f := by
  intro t q
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, ← add_assoc, h, ih]; ring
  | pred q ih =>
    have hh := h (t+(-(q:ℤ)-1)*n)
    rw [show t+(-(q:ℤ)-1)*n+n=t+(-(q:ℤ))*n by ring, ih] at hh
    linarith

theorem iterDeck {n : ℕ} (a : Presentation n) (h : ℕ) : Deck n a.g^[h] := by
  induction h with
  | zero => intro _ _; rfl
  | succ h ih =>
    intro t q
    simp only [Function.iterate_succ_apply', ih t q]
    exact deck_of a.periodic _ _

theorem reducePeriod {n : ℕ} (hn : 0<n) {P : ℤ → Prop}
    (shift : ∀ r q : ℤ, P r → P (r+q*n)) (part : ∀ r : ℤ, 0≤r → r<n → P r) :
    ∀ x, P x := by
  intro x
  have he := Int.emod_add_mul_ediv x n
  have hh := shift (x%n) (x/n) (part _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega)))
  rwa [mul_comm (x/(n:ℤ)), he] at hh

theorem even_local {n : ℕ} (hn : 0<n) (a : Presentation n) (h : ℕ)
    (hp : ∀ x : ℤ, 0≤x → x<n → a.g^[h] (x+1)=a.g^[h] x ∨
      a.g^[h] (x+1)=n+a.g^[h+1] x) : evenLE a h := by
  apply reducePeriod hn (part:=hp)
  intro r q hr
  rw [show r+q*n+1=r+1+q*n by ring, iterDeck a h, iterDeck a h, iterDeck a (h+1)]
  omega

theorem odd_local {n : ℕ} (hn : 0<n) (a : Presentation n) (h : ℕ)
    (hp : ∀ x : ℤ, 0≤x → x<n → a.g^[h] (x+1)=n+a.g^[h+1] x ∨
      a.g^[h+1] x=a.g^[h+1] (x+1)) : oddLE a h := by
  apply reducePeriod hn (part:=hp)
  intro r q hr
  rw [show r+q*n+1=r+1+q*n by ring, iterDeck a h, iterDeck a (h+1), iterDeck a (h+1)]
  omega

def move {n : ℕ} (a : Presentation n) (s : ℤ) : Presentation n where
  g x := a.g (x+s)-s
  mono := fun _ _ h => sub_le_sub_right (a.mono (by omega)) _
  positive x := by have := a.positive (x+s); omega
  periodic x := by rw [show x+n+s=x+s+n by ring,a.periodic]; ring
  connected i j h₁ h₂ h₃ h₄ := by
    have := a.connected (i+s) (j+s) (by omega) (by omega) (by omega) (by omega)
    omega

theorem move_iter {n : ℕ} (a : Presentation n) (s x : ℤ) (h : ℕ) :
    (move a s).g^[h] x=a.g^[h] (x+s)-s := by
  induction h with
  | zero => simp
  | succ h ih =>
    simp only [Function.iterate_succ_apply', ih]; change a.g (_-s+s)-s = _; rw [sub_add_cancel]

theorem move_even {n : ℕ} (a : Presentation n) (s : ℤ) (h : ℕ) :
    evenLE (move a s) h ↔ evenLE a h := by
  unfold evenLE
  simp only [move_iter]
  constructor
  · intro hyp x
    specialize hyp (x-s)
    rw [show x-s+1+s=x+1 by ring, sub_add_cancel] at hyp
    omega
  · intro hyp x
    specialize hyp (x+s)
    rw [show x+1+s=x+s+1 by ring]
    omega

theorem move_odd {n : ℕ} (a : Presentation n) (s : ℤ) (h : ℕ) :
    oddLE (move a s) h ↔ oddLE a h := by
  unfold oddLE
  simp only [move_iter]
  constructor
  · intro hyp x
    specialize hyp (x-s)
    rw [show x-s+1+s=x+1 by ring, sub_add_cancel] at hyp
    omega
  · intro hyp x
    specialize hyp (x+s)
    rw [show x+1+s=x+s+1 by ring]
    omega
private lemma sum_translate {n : ℕ} (g : ℤ → ℤ) (h : ∀ t : ℤ, g (t+n)=g t) (s : ℤ) :
    ∑ r : Fin n, g ((r.val:ℤ)+s) = ∑ r : Fin n, g (r.val:ℤ) := by
  cases n with
  | zero => simp
  | succ k =>
    let S (z : ℤ) := ∑ r : Fin (k+1), g ((r.val:ℤ)+z)
    have step (z : ℤ) : S (z+1) = S z := by
      unfold S
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun r : Fin (k+1) => g ((r.val:ℤ)+z))]
      simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,Fin.val_succ,Nat.cast_succ,Nat.cast_zero,zero_add]
      rw [show (k:ℤ)+(z+1)=z+(k+1:ℕ) by push_cast; ring, h]
      rw [add_comm (g z)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    have allz (z : ℤ) : S z = S 0 := by
      induction z using Int.induction_on with
      | zero => rfl
      | succ i ih => exact (step _).trans ih
      | pred i ih =>
        exact ((by simpa using step (-(i:ℤ)-1) : S (-(i:ℤ)) = S (-(i:ℤ)-1))).symm.trans ih
    simpa [S] using allz s

theorem dim_shift {n : ℕ} (a : Presentation n) (s : ℤ) :
    (∑ r : Fin n, ((n:ℤ)+a.g ((r.val:ℤ)+1+s)-((r.val:ℤ)+1+s)))=dimension a := by
  let G (t:ℤ) := (n:ℤ)+a.g (t+1)-(t+1)
  have hp (t:ℤ) : G (t+n)=G t := by
    dsimp [G]; rw [show t+n+1=t+1+n by ring,a.periodic]; ring
  simpa [G,dimension,add_right_comm] using sum_translate G hp s

end Peak355

namespace Valley355

def stop {n} (a : Presentation n) (u : ℤ) := (n:ℤ)+a.g u

def done {n} (a : Presentation n) : ℕ → ℤ → ℤ → Prop
  | 0,u,v => v=u ∨ v=stop a u
  | k+1,u,v => done a k v (stop a u)

theorem terminal {n} (a : Presentation n) (k : ℕ) (u v : ℤ)
    (h : v=u ∨ v=stop a u) : done a k u v := by
  induction k generalizing u v with
  | zero => exact h
  | succ k ih =>
    apply ih
    rcases h with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem iter_stop {n} (a : Presentation n) (h : ℕ) (u : ℤ) :
    a.g^[h] (stop a u)=n+a.g^[h+1] u := by
  have hp := Peak355.iterDeck a h (a.g u) 1
  simpa [stop,add_comm,Function.iterate_succ_apply] using hp

theorem even_done {n} (a : Presentation n) (h : ℕ) (u v : ℤ) :
    done a (2*h) u v ↔ a.g^[h] v=a.g^[h] u ∨ a.g^[h] v=n+a.g^[h+1] u := by
  induction h generalizing u v with
  | zero => simp [done,stop]
  | succ h ih =>
    rw [show 2*(h+1)=2*h+2 by omega]
    change done a (2*h) (stop a u) (stop a v) ↔ _
    rw [ih,iter_stop,iter_stop,iter_stop]; omega

theorem odd_done {n} (a : Presentation n) (h : ℕ) (u v : ℤ) :
    done a (2*h+1) u v ↔ a.g^[h] v=n+a.g^[h+1] u ∨ a.g^[h+1] u=a.g^[h+1] v := by
  change done a (2*h) v (stop a u) ↔ _
  rw [even_done,iter_stop]; omega

theorem global_done {n} (a : Presentation n) (k : ℕ) :
    globalLE a k ↔ ∀ u : ℤ, done a k u (u+1) := by
  unfold globalLE
  split
  · rename_i he
    conv_rhs => rw [show k=2*(k/2) by omega]
    simp only [even_done,evenLE]
  · rename_i he
    conv_rhs => rw [show k=2*(k/2)+1 by omega]
    simp only [odd_done,oddLE]

theorem locally_done {n} (hn : 0<n) (a : Presentation n) (k : ℕ)
    (hs : ∀ u : ℤ, 0≤u → u<n → done a k u (u+1)) : globalLE a k := by
  by_cases he : k%2=0
  · have E := Peak355.even_local hn a (k/2) (by
      intro u hu hv; apply (even_done ..).1
      simpa only [show 2*(k/2)=k by omega] using hs u hu hv)
    simpa [globalLE,he] using E
  · have O := Peak355.odd_local hn a (k/2) (by
      intro u hu hv; apply (odd_done ..).1
      simpa only [show 2*(k/2)+1=k by omega] using hs u hu hv)
    simpa [globalLE,he] using O

/-- A length-one projective ends the line, so each nonterminal syzygy
advances its left endpoint toward the last vertex. -/
theorem line_bound {n} (hn : 0<n) (a : Presentation n) {z : ℤ} (hz : stop a z=z+1) :
    globalLE a (n-1) := by
  let b := Peak355.move a z
  have hb : stop b 0=1 := by dsimp [stop,b,Peak355.move] at *; rw [zero_add]; omega
  have hp : stop b n=(n:ℤ)+1 := by
    have := b.periodic 0; dsimp [stop] at *; simp only [zero_add] at *; omega
  have bound (k : ℕ) (u v : ℤ) (hu : 1≤u) (hv : u≤v) (he : v≤stop b u)
      (hN : v≤n+1) (hk : (n:ℤ)-u≤k) : done b k u v := by
    induction k generalizing u v with
    | zero =>
      by_cases term : v=u ∨ v=stop b u
      · exact term
      have un : u≤n := by omega
      have := b.mono un
      dsimp [stop] at *; omega
    | succ k ih =>
      by_cases term : v=u ∨ v=stop b u
      · exact terminal b _ _ _ term
      have un : u≤n := by omega
      have en : stop b u≤n+1 := by
        have H := b.mono un; dsimp [stop] at *; omega
      exact ih v (stop b u) (by omega) he
        (by dsimp [stop]; have := b.mono hv; omega) en (by omega)
  have gb : globalLE b (n-1) := by
    apply (global_done ..).2
    intro u
    let t := (u-1)%n+1
    have t0 : 1≤t := by dsimp [t]; have := Int.emod_nonneg (u-1) (show (n:ℤ)≠0 by omega); omega
    have tN : t≤n := by dsimp [t]; have := Int.emod_lt_of_pos (u-1) (show 0<(n:ℤ) by omega); omega
    have H := bound (n-1) t (t+1) t0 (by omega) (by have := b.positive t; unfold stop; omega) (by omega) (by omega)
    have trans (k : ℕ) (x y q : ℤ) : done b k (x+q*n) (y+q*n) ↔ done b k x y := by
      have shift (v : ℤ) : stop b (v+q*n)=stop b v+q*n := by unfold stop; rw [Peak355.deck_of b.periodic]; omega
      induction k generalizing x y with
      | zero => change (_=_ ∨ _=_) ↔ (_=_ ∨ _=_); rw [shift]; omega
      | succ k ih => change done b k _ (stop b _) ↔ done b k _ (stop b _); rw [shift]; exact ih _ _
    have eqn : u=t+((u-1)/n)*n := by dsimp [t]; have := Int.emod_add_mul_ediv (u-1) n; rw [mul_comm ((u-1)/(n:ℤ))]; omega
    have hx := (trans (n-1) t (t+1) ((u-1)/n)).2 H
    rw [←eqn,show t+1+(u-1)/n*n=u+1 by omega] at hx; exact hx
  unfold globalLE at gb ⊢
  split at gb <;> split <;> first | contradiction | exact (Peak355.move_even ..).1 gb | exact (Peak355.move_odd ..).1 gb
end Valley355

namespace Valley355

def lengthAt {n} (a : Presentation n) (t : ℤ) := stop a t-t

theorem dim_sum {n} (a : Presentation n) : dimension a=∑ i : Fin n, lengthAt a i.val := by
  simpa [lengthAt,stop] using (Peak355.dim_shift a (-1)).symm

def special (b : Bool) : ℤ := if b then 3 else 1
def excess (b : Bool) : ℕ := if b then 1 else 0
def lengths (n : ℕ) (b : Bool) (t : ℤ) : ℤ :=
  if t%n=(n:ℤ)-1 then special b else 2

def model (n : ℕ) (b : Bool) : Presentation n where
  g t := t+lengths n b t-n
  mono := by
    intro x y h
    rcases h.eq_or_lt with rfl|h
    · rfl
    · change x+lengths n b x-n ≤ y+lengths n b y-n
      by_cases X : x%n=(n:ℤ)-1 <;> by_cases Y : y%n=(n:ℤ)-1 <;> cases b <;> simp [lengths,special,X,Y] <;> omega
  periodic t := by simp [lengths]; omega
  positive t := by cases b <;> unfold lengths special <;> split <;> simp
  connected i j hl hu hi hj := by
    have ri : i%n=(n:ℤ)-1 := by by_contra h; simp [lengths,h] at hi
    have rj : j%n=(n:ℤ)-1 := by by_contra h; simp [lengths,h] at hj
    have div := Int.modEq_iff_dvd.mp (show Int.ModEq (n:ℤ) i j from ri.trans rj.symm)
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) div
    omega

theorem model_stop (n : ℕ) (b : Bool) (t : ℤ) :
    stop (model n b) t=t+lengths n b t := by dsimp [stop,model]; omega

theorem regular_len {n : ℕ} (b : Bool) {t : ℤ} (h0 : 0≤t) (h : t<(n:ℤ)-1) :
    lengths n b t=2 := by simp [lengths,Int.emod_eq_of_lt h0 (show t<n by omega),ne_of_lt h]

theorem last_len {n : ℕ} (hn : 2≤n) (b : Bool) :
    lengths n b ((n:ℤ)-1)=special b := by simp [lengths,Int.emod_eq_of_lt (by omega : 0≤(n:ℤ)-1) (by omega : (n:ℤ)-1<n)]

theorem model_dim {n} (hn : 2≤n) (b : Bool) :
    dimension (model n b)=2*((n:ℤ)-1)+special b := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  rw [dim_sum,Fin.sum_univ_castSucc]
  simp only [lengthAt,model_stop,add_sub_cancel_left,Fin.val_castSucc,Fin.val_last]
  have last : (N:ℤ)=((N+1:ℕ):ℤ)-1 := by omega
  have fin := last_len hn b
  rw [←last] at fin
  rw [fin]
  have all2 : ∀ i : Fin N, lengths (N+1) b i.val=2 := fun i =>
    regular_len b (by omega) (by have := i.isLt; omega)
  simp [all2]; ring

theorem end_test {n} (hn : 2≤n) (b : Bool) (k : ℕ) :
    done (model n b) k ((n:ℤ)-1) n ↔ excess b≤k := by
  have hN : lengths n b (n:ℤ)=2 := by simp [lengths,show (0:ℤ)≠(n:ℤ)-1 by omega]
  have h := model_stop n b (n-1)
  rw [last_len hn] at h
  cases b with
  | false =>
    have ht : (n:ℤ)=stop (model n false) (n-1) := by simp [special] at h; omega
    exact ⟨fun _ => Nat.zero_le _,fun _ => terminal _ _ _ _ (Or.inr ht)⟩
  | true =>
    simp [special] at h
    cases k with
    | zero => change (_=_ ∨ _=_) ↔ 1≤0; omega
    | succ k =>
      have hs := model_stop n true n
      rw [hN] at hs
      exact ⟨fun _ => by simp [excess],fun _ => terminal _ k _ _ (Or.inr (by omega))⟩

theorem model_test {n} (hn : 2≤n) (b : Bool) (s k : ℕ) (hs : s<n) :
    done (model n b) k ((n:ℤ)-1-s) ((n:ℤ)-s) ↔ s+excess b≤k := by
  induction s generalizing k with
  | zero => simpa using end_test hn b k
  | succ s ih =>
    let u : ℤ := (n:ℤ)-1-(s+1:ℕ)
    have h : stop (model n b) u=u+2 := by rw [model_stop,regular_len b (by dsimp [u]; omega) (by dsimp [u]; omega)]
    change done (model n b) k u ((n:ℤ)-(s+1:ℕ)) ↔ _
    cases k with
    | zero => change (_=_ ∨ _=_) ↔ _; dsimp [u] at *; omega
    | succ k =>
      change done (model n b) k _ (stop _ u) ↔ _
      rw [h,show (n:ℤ)-(s+1:ℕ)=(n:ℤ)-1-s by omega,show u+2=(n:ℤ)-s by dsimp [u]; omega,ih k (by omega)]
      omega

theorem exact_model {n} (hn : 2≤n) (b : Bool) :
    dimension (model n b) ∈ dims n (n-1+excess b) := by
  refine ⟨_,rfl,locally_done (by omega) _ _ ?_, Or.inr ?_⟩
  · intro u hu hv
    let s := ((n:ℤ)-1-u).toNat
    have hs : s<n := by dsimp [s]; omega
    have h := (model_test hn b s (n-1+excess b) hs).2 (by omega)
    have e : (n:ℤ)-1-s=u := by dsimp [s]; omega
    rwa [e,show (n:ℤ)-s=u+1 by omega] at h
  · intro hk
    have h := (global_done ..).1 hk 0
    have ht := model_test hn b (n-1) (n-1+excess b-1) (by omega)
    rw [show (n:ℤ)-1-((n-1:ℕ):ℤ)=0 by omega,show (n:ℤ)-((n-1:ℕ):ℤ)=1 by omega] at ht
    have := ht.1 h
    omega
end Valley355

namespace Valley355
private theorem lower_one {n} (a : Presentation n) (i : Fin n) :
    1≤stop a i.val-i.val := by have := a.positive i.val; dsimp [stop]; omega

theorem all_lower {n} (a : Presentation n) : 2*(n:ℤ)-1 ≤ dimension a := by
  classical
  rw [dim_sum]; unfold lengthAt
  let L (i : Fin n) := stop a i.val-i.val
  change _ ≤ ∑ i : Fin n, L i
  by_cases ex : ∃ i : Fin n, L i=1
  · obtain ⟨i,hi⟩ := ex
    have HH (j : Fin n) (hj : j≠i) : 2≤L j := by
      have h := lower_one a j
      by_contra! bad
      have eqj : L j=1 := by change 1≤L j at h; omega
      have unique (p q : Fin n) (hp : L p=1) (hq : L q=1) (hpq : p.val≤q.val) : p=q := by
        have hp' := p.isLt; have hq' := q.isLt
        dsimp [L,stop] at hp hq
        have hh := a.connected p.val q.val (by omega) (by omega) (by omega) (by omega)
        exact Fin.ext (by omega)
      rcases le_total j.val i.val with h|h
      · exact hj (unique j i eqj hi h)
      · exact hj (unique i j hi eqj h).symm
    have lo : ∑ j ∈ (Finset.univ.erase i), (2:ℤ) ≤ ∑ j ∈ (Finset.univ.erase i), L j :=
      Finset.sum_le_sum fun j hj => HH j (Finset.mem_erase.mp hj).1
    have nc := i.isLt
    have ct : (Finset.univ.erase i).card=n-1 := by simp
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),hi]
    simp only [Finset.sum_const,ct,nsmul_eq_mul] at lo
    omega
  · have lo : ∑ _ : Fin n, (2:ℤ) ≤ ∑ i : Fin n, L i := by
      apply Finset.sum_le_sum
      intro i _
      have h := lower_one a i; change 1≤L i at h
      have hne : L i≠1 := fun e => ex ⟨i,e⟩
      omega
    simp at lo; omega

theorem cyclic_lower {n k : ℕ} (hn : 2≤n) (a : Presentation n)
    (hg : globalLE a k) (hline : ¬globalLE a (n-1)) : 2*(n:ℤ)+1≤dimension a := by
  classical
  have two (t : ℤ) : t+2≤stop a t := by
    have hp := a.positive t
    have he : stop a t≠t+1 := fun h => hline (line_bound (by omega) a h)
    change t<stop a t at hp; omega
  have ex : ∃ i : Fin n, i.val+2<stop a i.val := by
    by_contra! small
    have reg : ∀ t : ℤ, stop a t=t+2 := by
      apply Peak355.reducePeriod (P:=fun t => stop a t=t+2) (show 0<n by omega)
      · intro r q h
        dsimp [stop] at *; rw [Peak355.deck_of a.periodic]; omega
      · intro r hr hr'
        let i : Fin n := ⟨r.toNat,by omega⟩
        have e : (i.val:ℤ)=r := by dsimp [i]; omega
        have h := small i; rw [e] at h; have := two r; omega
    have never (j : ℕ) (t : ℤ) : ¬done a j t (t+1) := by
      induction j generalizing t with
      | zero => change ¬(_=_ ∨ _=_); rw [reg]; omega
      | succ j ih =>
        change ¬done a j (t+1) (stop a t)
        rw [reg,show t+2=t+1+1 by omega]; exact ih (t+1)
    exact never k 0 ((global_done ..).1 hg 0)
  obtain ⟨i,hi⟩ := ex
  rw [dim_sum]; unfold lengthAt
  have inc : ∑ _ : Fin n, (2:ℤ) < ∑ j : Fin n, (stop a j.val-j.val) := by
    apply Finset.sum_lt_sum
    · intro j _; have := two j.val; omega
    · exact ⟨i,Finset.mem_univ _,by omega⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at inc
  omega
end Valley355

namespace Valley355

/-- At the turning point the minimum is 2n−1. -/
theorem line_minimum {n : ℕ} (hn : 2≤n) : IsLeast (dims n (n-1)) (2*(n:ℤ)-1) := by
  constructor
  · have h := exact_model hn false
    rw [model_dim hn] at h
    simpa [special,excess,show 2*((n:ℤ)-1)+1=2*n-1 by omega] using h
  · rintro _ ⟨a,rfl,_,_⟩
    exact all_lower a

/-- One global dimension later the minimum is 2n+1. -/
theorem cycle_minimum {n : ℕ} (hn : 2≤n) : IsLeast (dims n n) (2*(n:ℤ)+1) := by
  constructor
  · have h := exact_model hn true
    rw [model_dim hn] at h
    simpa [special,excess,show n-1+1=n by omega,show 2*((n:ℤ)-1)+3=2*n+1 by omega] using h
  · rintro _ ⟨a,rfl,hk,he⟩
    exact cyclic_lower hn a hk (he.resolve_left (by omega))

theorem printed_minima_false : ¬minimaQuestion := by
  intro H
  have h := (H 2 1 (by decide) (by decide) _ _ (line_minimum (n:=2) (by decide))
    (cycle_minimum (n:=2) (by decide))).1 (by decide)
  omega
end Valley355

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355705.main) :=
  fun both => Valley355.printed_minima_false both.1
