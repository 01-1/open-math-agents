import OMAStatements.S_arxiv_1806_07720

/-!
The even diagonal six-edge case for 4-uniform loose cycles.
Omidi and Shahsiah give the odd diagonal value at length five and the
two consecutive bounds 20 and 21 at length six (arXiv:1603.01697).
The proof below gives the 19-vertex lower coloring and reduces the upper
bound to colorings of 20 vertices with six specified red edges. H1 is
this last finite claim. H2 and H3 are the other diagonal cases and the
strictly off-diagonal cases of the general Ramsey conjecture.
-/
open OMA.S_arxiv_1806_07720
namespace OMA.R_arxiv_1806_07720_R1

def H1 : Prop :=
  ∀ c : Finset (Fin 20) → Bool,
    c {0,1,2,3} = true → c {3,4,5,6} = true → c {6,7,8,9} = true →
    c {9,10,11,12} = true → c {0,12,13,14} = true → c {1,2,3,15} = true →
    HasCycle 20 4 6 c true ∨ HasCycle 20 4 6 c false

def H2 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 3 ≤ n → (k ≠ 4 ∨ n ≠ 6) →
    IsLeast {N | RamseyProp k n n N} ((k-1)*n+(n-1)/2)

def H3 : Prop :=
  ∀ k n m : ℕ, 3 ≤ k → 3 ≤ m → m < n →
    IsLeast {N | RamseyProp k n m N} ((k-1)*n+(m-1)/2)

theorem six_lower_bound {N : ℕ} (small : N ≤ 19) : ¬ RamseyProp 4 6 6 N := by
  classical
  let col (e : Finset (Fin N)) : Bool := decide (∀ v ∈ e, v.val < 17)
  intro h
  rcases h col with ⟨f,inj,edges⟩ | ⟨f,inj,edges⟩
  · have lo (v : Fin 18) : (f v.val).val < 17 := by
      have ix : v.val / 3 < 6 := by omega
      have red := edges (v.val / 3) ix
      have allSmall := of_decide_eq_true red
      apply allSmall (f v.val)
      apply Finset.mem_image.mpr
      refine ⟨v.val%3, Finset.mem_range.mpr (by omega), ?_⟩
      congr 1
      change (v.val / 3 * 3 + v.val%3)%18 = v.val
      omega
    let enc (v : Fin 18) : Fin 17 := ⟨(f v.val).val,lo v⟩
    have inject : Function.Injective enc := by
      intro v w eq
      apply Fin.ext
      exact inj v.isLt w.isLt (Fin.ext (congrArg (fun z : Fin 17 => z.val) eq))
    have impossible := Fintype.card_le_of_injective enc inject
    simp at impossible
  · have hit (i : ℕ) (hi : i < 6) :
        ∃ j : ℕ, j < 4 ∧ 17 ≤ (f ((i*3+j)%18)).val := by
      by_contra! none
      have c := edges i hi
      have allSmall : ∀ v ∈ (Finset.range 4).image (fun j => f ((i*3+j)%18)), v.val < 17 := by
        intro v hv
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
        exact none j (Finset.mem_range.mp hj)
      change decide (∀ v ∈ (Finset.range 4).image (fun j => f ((i*3+j)%18)), v.val < 17) = false at c
      exact (Bool.noConfusion ((decide_eq_true allSmall).symm.trans c))
    obtain ⟨a,ha,higha⟩ := hit 0 (by decide)
    obtain ⟨b,hb,highb⟩ := hit 2 (by decide)
    obtain ⟨c,hc,highc⟩ := hit 4 (by decide)
    let x := (0*3+a)%18
    let y := (2*3+b)%18
    let z := (4*3+c)%18
    have neq {u v : ℕ} (hu : u<18) (hv : v<18) (hd : u≠v) : (f u).val ≠ (f v).val :=
      fun eq => hd (inj hu hv (Fin.ext eq))
    have hxy : (f x).val ≠ (f y).val := neq (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by dsimp [x,y]; omega)
    have hxz : (f x).val ≠ (f z).val := neq (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by dsimp [x,z]; omega)
    have hyz : (f y).val ≠ (f z).val := neq (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by dsimp [y,z]; omega)
    change 17 ≤ (f x).val at higha
    change 17 ≤ (f y).val at highb
    change 17 ≤ (f z).val at highc
    have hx := (f x).isLt
    have hy := (f y).isLt
    have hz := (f z).isLt
    omega

theorem cycle_push {M N k n : ℕ} (e : Fin M ↪ Fin N) (col : Finset (Fin N) → Bool)
    {b : Bool} (h : HasCycle M k n (fun s => col (s.image e)) b) : HasCycle N k n col b := by
  obtain ⟨f,inj,edges⟩ := h
  refine ⟨fun v => e (f v), ?_, ?_⟩
  · intro x hx y hy eq
    exact inj hx hy (e.injective eq)
  intro i hi
  simpa only [Finset.image_image,Function.comp_def] using edges i hi

theorem reverse_cycle {N k n : ℕ} (col : Finset (Fin N) → Bool) {b : Bool}
    (h : HasCycle N k n (fun s => !(col s)) b) : HasCycle N k n col (!b) := by
  obtain ⟨f,inj,edges⟩ := h
  refine ⟨f,inj,fun i hi => ?_⟩
  simpa using congrArg Bool.not (edges i hi)

theorem labeled_to_red_five
    (core : ∀ col : Finset (Fin 20) → Bool,
      (∀ i < 5, col ((Finset.range 4).image
        (fun j => (⟨(3*i+j)%15,by omega⟩ : Fin 20)))=true) →
      HasCycle 20 4 6 col true ∨ HasCycle 20 4 6 col false)
    (col : Finset (Fin 20) → Bool) (five : HasCycle 20 4 5 col true) :
    HasCycle 20 4 6 col true ∨ HasCycle 20 4 6 col false := by
  classical
  obtain ⟨f,inj,edges⟩ := five
  let a (v : Fin 15) : Fin 20 := ⟨v.val,by omega⟩
  let g (v : Fin 15) : Fin 20 := f v.val
  have ai : Function.Injective a := fun _ _ e => Fin.ext (congrArg (fun u : Fin 20 => u.val) e)
  have gi : Function.Injective g := fun x y eq => Fin.ext (inj x.isLt y.isLt eq)
  obtain ⟨σ,extend⟩ := Equiv.Perm.exists_extending_pair a g ai gi
  let e := σ.toEmbedding
  let col' (s : Finset (Fin 20)) := col (s.image e)
  have good : ∀ i < 5, col' ((Finset.range 4).image
      (fun j => (⟨(3*i+j)%15,by omega⟩ : Fin 20)))=true := by
    intro i hi
    have act (j : ℕ) : e (⟨(3*i+j)%15,by omega⟩ : Fin 20) = f ((3*i+j)%15) :=
      extend ⟨(3*i+j)%15,Nat.mod_lt _ (by decide)⟩
    dsimp only [col']
    rw [Finset.image_image]
    simp only [Function.comp_def,act]
    simpa only [show 4-1=3 by decide,show 3*5=15 by decide,Nat.mul_comm i 3] using edges i hi
  exact (core col' good).imp (cycle_push e col) (cycle_push e col)

theorem twenty_from_five (atSeventeen : RamseyProp 4 5 5 17)
    (upgrade : ∀ col : Finset (Fin 20) → Bool, HasCycle 20 4 5 col true →
      HasCycle 20 4 6 col true ∨ HasCycle 20 4 6 col false) : RamseyProp 4 6 6 20 := by
  intro col
  let e : Fin 17 ↪ Fin 20 :=
    ⟨fun v => ⟨v.val,by omega⟩, fun _ _ h => Fin.ext (congrArg (fun u : Fin 20 => u.val) h)⟩
  rcases atSeventeen (fun s => col (s.image e)) with red|blue
  · exact upgrade col (cycle_push e col red)
  · obtain ⟨f,inj,edges⟩ := cycle_push e col blue
    have five : HasCycle 20 4 5 (fun s => !(col s)) true :=
      ⟨f,inj,fun i hi => by simp [edges i hi]⟩
    rcases upgrade _ five with red|blue
    · exact .inr (reverse_cycle col red)
    · exact .inl (reverse_cycle col blue)

theorem transfer_hypercycle {col : Finset (Fin 20) → Bool} {b : Bool}
    (f : Fin 20 → Fin 20) (hf : Function.Injective f)
    (h : HasCycle 20 4 6 (fun s => col (s.image f)) b) :
    HasCycle 20 4 6 col b := by
  obtain ⟨g,hg,hc⟩ := h
  refine ⟨fun n => f (g n), ?_, ?_⟩
  · intro a ha c hc he
    exact hg ha hc (hf he)
  · intro i hi
    have hi' := hc i hi
    change col (((Finset.range 4).image (fun j => g ((i * (4 - 1) + j) % ((4 - 1) * 6)))).image f) = b at hi'
    rw [Finset.image_image, Function.comp_def] at hi'
    exact hi'

theorem prohibit_listed_cycle {col : Finset (Fin 20) → Bool} {b : Bool}
    (h : ¬ HasCycle 20 4 6 col b)
    (xs : Array (Fin 20)) (inv : Array Nat)
    (hInv : ∀ i : Fin 18, inv[(xs[i.val]?.getD 0).val]? = some i.val)
    (e0 e1 e2 e3 e4 e5 : Finset (Fin 20))
    (he : ∀ i : Fin 6, (Finset.range 4).image (fun j => xs[(i.val * 3 + j) % 18]?.getD 0) = #[e0,e1,e2,e3,e4,e5][i.val]!)
    (h0 : col e0 = b) (h1 : col e1 = b) (h2 : col e2 = b)
    (h3 : col e3 = b) (h4 : col e4 = b) (h5 : col e5 = b) : False := by
  let vertex (xs : Array (Fin 20)) (i : Nat) : Fin 20 := xs[i]?.getD 0
  let edgeAt (xs : Array (Fin 20)) (i : Nat) := (Finset.range 4).image (fun j => vertex xs ((i*3+j)%18))
  apply h
  refine ⟨vertex xs, ?_, ?_⟩
  · intro a ha c hc heq
    have va := hInv ⟨a, ha⟩
    have vc := hInv ⟨c, hc⟩
    change inv[(vertex xs a).val]? = some a at va
    change inv[(vertex xs c).val]? = some c at vc
    rw [heq] at va
    exact Option.some.inj (va.symm.trans vc)
  · intro i hi
    let ix : Fin 6 := ⟨i,hi⟩
    change col (edgeAt xs ix.val) = b
    change col ((Finset.range 4).image (fun j => xs[(ix.val*3+j)%18]?.getD 0)) = b
    rw [he ix]
    have allColors : ∀ y : Fin 6, col (#[e0,e1,e2,e3,e4,e5][y.val]!) = b := by
      intro y
      fin_cases y <;> assumption
    exact allColors ix


set_option maxHeartbeats 0 in
theorem labeled_five_of_normalized
    (rooted : ∀ c : Finset (Fin 20) → Bool,
      c {0,1,2,3} = true → c {3,4,5,6} = true → c {6,7,8,9} = true → c {9,10,11,12} = true → c {0,12,13,14} = true → c {1,2,3,15} = true →
      HasCycle 20 4 6 c true ∨ HasCycle 20 4 6 c false)
    (col : Finset (Fin 20) → Bool)
    (h : ∀ i < 5, col ((Finset.range 4).image (fun j => (⟨(3*i+j)%15, by omega⟩ : Fin 20))) = true) :
    HasCycle 20 4 6 col true ∨ HasCycle 20 4 6 col false := by
  by_contra! no
  have r0 : col {0,1,2,3} = true := by
    convert h 0 (by decide) using 2 <;> decide
  have r1 : col {3,4,5,6} = true := by
    convert h 1 (by decide) using 2 <;> decide
  have r2 : col {6,7,8,9} = true := by
    convert h 2 (by decide) using 2 <;> decide
  have r3 : col {9,10,11,12} = true := by
    convert h 3 (by decide) using 2 <;> decide
  have r4 : col {0,12,13,14} = true := by
    convert h 4 (by decide) using 2 <;> decide
  have q0 : col {0,1,2,15} = false := by
    by_cases hx : col {0,1,2,15} = true
    · let f (i : Fin 20) : Fin 20 := (#[3,2,1,0,14,13,12,11,10,9,8,7,6,5,4,15,16,17,18,19] : Array (Fin 20))[i.val]!
      have hf : Function.Injective f := by decide
      have rot := rooted (fun s => col (s.image f))
        (by change col (({0,1,2,3} : Finset (Fin 20)).image f) = true
            rw [show ({0,1,2,3} : Finset (Fin 20)).image f = {0,1,2,3} by decide]
            exact r0)
        (by change col (({3,4,5,6} : Finset (Fin 20)).image f) = true
            rw [show ({3,4,5,6} : Finset (Fin 20)).image f = {0,12,13,14} by decide]
            exact r4)
        (by change col (({6,7,8,9} : Finset (Fin 20)).image f) = true
            rw [show ({6,7,8,9} : Finset (Fin 20)).image f = {9,10,11,12} by decide]
            exact r3)
        (by change col (({9,10,11,12} : Finset (Fin 20)).image f) = true
            rw [show ({9,10,11,12} : Finset (Fin 20)).image f = {6,7,8,9} by decide]
            exact r2)
        (by change col (({0,12,13,14} : Finset (Fin 20)).image f) = true
            rw [show ({0,12,13,14} : Finset (Fin 20)).image f = {3,4,5,6} by decide]
            exact r1)
        (by change col (({1,2,3,15} : Finset (Fin 20)).image f) = true
            rw [show ({1,2,3,15} : Finset (Fin 20)).image f = {0,1,2,15} by decide]
            exact hx)
      exact False.elim (rot.elim (fun z => no.1 (transfer_hypercycle f hf z))
        (fun z => no.2 (transfer_hypercycle f hf z)))
    · simpa using hx
  have q1 : col {1,2,3,17} = false := by
    by_cases hx : col {1,2,3,17} = true
    · let f (i : Fin 20) : Fin 20 := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,15,16,18,19] : Array (Fin 20))[i.val]!
      have hf : Function.Injective f := by decide
      have rot := rooted (fun s => col (s.image f))
        (by change col (({0,1,2,3} : Finset (Fin 20)).image f) = true
            rw [show ({0,1,2,3} : Finset (Fin 20)).image f = {0,1,2,3} by decide]
            exact r0)
        (by change col (({3,4,5,6} : Finset (Fin 20)).image f) = true
            rw [show ({3,4,5,6} : Finset (Fin 20)).image f = {3,4,5,6} by decide]
            exact r1)
        (by change col (({6,7,8,9} : Finset (Fin 20)).image f) = true
            rw [show ({6,7,8,9} : Finset (Fin 20)).image f = {6,7,8,9} by decide]
            exact r2)
        (by change col (({9,10,11,12} : Finset (Fin 20)).image f) = true
            rw [show ({9,10,11,12} : Finset (Fin 20)).image f = {9,10,11,12} by decide]
            exact r3)
        (by change col (({0,12,13,14} : Finset (Fin 20)).image f) = true
            rw [show ({0,12,13,14} : Finset (Fin 20)).image f = {0,12,13,14} by decide]
            exact r4)
        (by change col (({1,2,3,15} : Finset (Fin 20)).image f) = true
            rw [show ({1,2,3,15} : Finset (Fin 20)).image f = {1,2,3,17} by decide]
            exact hx)
      exact False.elim (rot.elim (fun z => no.1 (transfer_hypercycle f hf z))
        (fun z => no.2 (transfer_hypercycle f hf z)))
    · simpa using hx
  have q2 : col {4,5,6,16} = false := by
    by_cases hx : col {4,5,6,16} = true
    · let f (i : Fin 20) : Fin 20 := (#[3,4,5,6,7,8,9,10,11,12,13,14,0,1,2,16,15,17,18,19] : Array (Fin 20))[i.val]!
      have hf : Function.Injective f := by decide
      have rot := rooted (fun s => col (s.image f))
        (by change col (({0,1,2,3} : Finset (Fin 20)).image f) = true
            rw [show ({0,1,2,3} : Finset (Fin 20)).image f = {3,4,5,6} by decide]
            exact r1)
        (by change col (({3,4,5,6} : Finset (Fin 20)).image f) = true
            rw [show ({3,4,5,6} : Finset (Fin 20)).image f = {6,7,8,9} by decide]
            exact r2)
        (by change col (({6,7,8,9} : Finset (Fin 20)).image f) = true
            rw [show ({6,7,8,9} : Finset (Fin 20)).image f = {9,10,11,12} by decide]
            exact r3)
        (by change col (({9,10,11,12} : Finset (Fin 20)).image f) = true
            rw [show ({9,10,11,12} : Finset (Fin 20)).image f = {0,12,13,14} by decide]
            exact r4)
        (by change col (({0,12,13,14} : Finset (Fin 20)).image f) = true
            rw [show ({0,12,13,14} : Finset (Fin 20)).image f = {0,1,2,3} by decide]
            exact r0)
        (by change col (({1,2,3,15} : Finset (Fin 20)).image f) = true
            rw [show ({1,2,3,15} : Finset (Fin 20)).image f = {4,5,6,16} by decide]
            exact hx)
      exact False.elim (rot.elim (fun z => no.1 (transfer_hypercycle f hf z))
        (fun z => no.2 (transfer_hypercycle f hf z)))
    · simpa using hx
  have q3 : col {4,5,6,17} = false := by
    by_cases hx : col {4,5,6,17} = true
    · let f (i : Fin 20) : Fin 20 := (#[3,4,5,6,7,8,9,10,11,12,13,14,0,1,2,17,15,16,18,19] : Array (Fin 20))[i.val]!
      have hf : Function.Injective f := by decide
      have rot := rooted (fun s => col (s.image f))
        (by change col (({0,1,2,3} : Finset (Fin 20)).image f) = true
            rw [show ({0,1,2,3} : Finset (Fin 20)).image f = {3,4,5,6} by decide]
            exact r1)
        (by change col (({3,4,5,6} : Finset (Fin 20)).image f) = true
            rw [show ({3,4,5,6} : Finset (Fin 20)).image f = {6,7,8,9} by decide]
            exact r2)
        (by change col (({6,7,8,9} : Finset (Fin 20)).image f) = true
            rw [show ({6,7,8,9} : Finset (Fin 20)).image f = {9,10,11,12} by decide]
            exact r3)
        (by change col (({9,10,11,12} : Finset (Fin 20)).image f) = true
            rw [show ({9,10,11,12} : Finset (Fin 20)).image f = {0,12,13,14} by decide]
            exact r4)
        (by change col (({0,12,13,14} : Finset (Fin 20)).image f) = true
            rw [show ({0,12,13,14} : Finset (Fin 20)).image f = {0,1,2,3} by decide]
            exact r0)
        (by change col (({1,2,3,15} : Finset (Fin 20)).image f) = true
            rw [show ({1,2,3,15} : Finset (Fin 20)).image f = {4,5,6,17} by decide]
            exact hx)
      exact False.elim (rot.elim (fun z => no.1 (transfer_hypercycle f hf z))
        (fun z => no.2 (transfer_hypercycle f hf z)))
    · simpa using hx
  have q4 : col {6,7,8,18} = false := by
    by_cases hx : col {6,7,8,18} = true
    · let f (i : Fin 20) : Fin 20 := (#[9,8,7,6,5,4,3,2,1,0,14,13,12,11,10,18,15,16,17,19] : Array (Fin 20))[i.val]!
      have hf : Function.Injective f := by decide
      have rot := rooted (fun s => col (s.image f))
        (by change col (({0,1,2,3} : Finset (Fin 20)).image f) = true
            rw [show ({0,1,2,3} : Finset (Fin 20)).image f = {6,7,8,9} by decide]
            exact r2)
        (by change col (({3,4,5,6} : Finset (Fin 20)).image f) = true
            rw [show ({3,4,5,6} : Finset (Fin 20)).image f = {3,4,5,6} by decide]
            exact r1)
        (by change col (({6,7,8,9} : Finset (Fin 20)).image f) = true
            rw [show ({6,7,8,9} : Finset (Fin 20)).image f = {0,1,2,3} by decide]
            exact r0)
        (by change col (({9,10,11,12} : Finset (Fin 20)).image f) = true
            rw [show ({9,10,11,12} : Finset (Fin 20)).image f = {0,12,13,14} by decide]
            exact r4)
        (by change col (({0,12,13,14} : Finset (Fin 20)).image f) = true
            rw [show ({0,12,13,14} : Finset (Fin 20)).image f = {9,10,11,12} by decide]
            exact r3)
        (by change col (({1,2,3,15} : Finset (Fin 20)).image f) = true
            rw [show ({1,2,3,15} : Finset (Fin 20)).image f = {6,7,8,18} by decide]
            exact hx)
      exact False.elim (rot.elim (fun z => no.1 (transfer_hypercycle f hf z))
        (fun z => no.2 (transfer_hypercycle f hf z)))
    · simpa using hx
  have q5 : col {10,11,12,18} = false := by
    by_cases hx : col {10,11,12,18} = true
    · let f (i : Fin 20) : Fin 20 := (#[9,10,11,12,13,14,0,1,2,3,4,5,6,7,8,18,15,16,17,19] : Array (Fin 20))[i.val]!
      have hf : Function.Injective f := by decide
      have rot := rooted (fun s => col (s.image f))
        (by change col (({0,1,2,3} : Finset (Fin 20)).image f) = true
            rw [show ({0,1,2,3} : Finset (Fin 20)).image f = {9,10,11,12} by decide]
            exact r3)
        (by change col (({3,4,5,6} : Finset (Fin 20)).image f) = true
            rw [show ({3,4,5,6} : Finset (Fin 20)).image f = {0,12,13,14} by decide]
            exact r4)
        (by change col (({6,7,8,9} : Finset (Fin 20)).image f) = true
            rw [show ({6,7,8,9} : Finset (Fin 20)).image f = {0,1,2,3} by decide]
            exact r0)
        (by change col (({9,10,11,12} : Finset (Fin 20)).image f) = true
            rw [show ({9,10,11,12} : Finset (Fin 20)).image f = {3,4,5,6} by decide]
            exact r1)
        (by change col (({0,12,13,14} : Finset (Fin 20)).image f) = true
            rw [show ({0,12,13,14} : Finset (Fin 20)).image f = {6,7,8,9} by decide]
            exact r2)
        (by change col (({1,2,3,15} : Finset (Fin 20)).image f) = true
            rw [show ({1,2,3,15} : Finset (Fin 20)).image f = {10,11,12,18} by decide]
            exact hx)
      exact False.elim (rot.elim (fun z => no.1 (transfer_hypercycle f hf z))
        (fun z => no.2 (transfer_hypercycle f hf z)))
    · simpa using hx
  have q6 : col {12,13,14,15} = false := by
    by_cases hx : col {12,13,14,15} = true
    · let f (i : Fin 20) : Fin 20 := (#[0,14,13,12,11,10,9,8,7,6,5,4,3,2,1,15,16,17,18,19] : Array (Fin 20))[i.val]!
      have hf : Function.Injective f := by decide
      have rot := rooted (fun s => col (s.image f))
        (by change col (({0,1,2,3} : Finset (Fin 20)).image f) = true
            rw [show ({0,1,2,3} : Finset (Fin 20)).image f = {0,12,13,14} by decide]
            exact r4)
        (by change col (({3,4,5,6} : Finset (Fin 20)).image f) = true
            rw [show ({3,4,5,6} : Finset (Fin 20)).image f = {9,10,11,12} by decide]
            exact r3)
        (by change col (({6,7,8,9} : Finset (Fin 20)).image f) = true
            rw [show ({6,7,8,9} : Finset (Fin 20)).image f = {6,7,8,9} by decide]
            exact r2)
        (by change col (({9,10,11,12} : Finset (Fin 20)).image f) = true
            rw [show ({9,10,11,12} : Finset (Fin 20)).image f = {3,4,5,6} by decide]
            exact r1)
        (by change col (({0,12,13,14} : Finset (Fin 20)).image f) = true
            rw [show ({0,12,13,14} : Finset (Fin 20)).image f = {0,1,2,3} by decide]
            exact r0)
        (by change col (({1,2,3,15} : Finset (Fin 20)).image f) = true
            rw [show ({1,2,3,15} : Finset (Fin 20)).image f = {12,13,14,15} by decide]
            exact hx)
      exact False.elim (rot.elim (fun z => no.1 (transfer_hypercycle f hf z))
        (fun z => no.2 (transfer_hypercycle f hf z)))
    · simpa using hx
  have a : col {0,1,15,16} = true := by
    by_contra! hbad
    have hh : col {0,1,15,16} = false := by simpa using hbad
    exact prohibit_listed_cycle no.2 #[15,0,16,1,2,3,17,4,5,6,7,8,18,10,11,12,13,14] #[1,3,4,5,7,8,9,10,11,0,13,14,15,16,17,0,2,6,12,0] (by decide)
      {0,1,15,16} {1,2,3,17} {4,5,6,17} {6,7,8,18} {10,11,12,18} {12,13,14,15} (by decide) hh q1 q3 q4 q5 q6
  have b : col {2,3,16,17} = true := by
    by_contra! hbad
    have hh : col {2,3,16,17} = false := by simpa using hbad
    exact prohibit_listed_cycle no.2 #[16,3,17,2,0,1,15,13,14,12,10,11,18,7,8,6,4,5] #[4,5,3,1,16,17,15,13,14,0,10,11,9,7,8,6,0,2,12,0] (by decide)
      {2,3,16,17} {0,1,2,15} {12,13,14,15} {10,11,12,18} {6,7,8,18} {4,5,6,16} (by decide) hh q0 q6 q5 q4 q2
  exact prohibit_listed_cycle no.1 #[0,1,15,16,2,17,3,4,5,6,7,8,9,10,11,12,13,14] #[0,1,4,6,7,8,9,10,11,12,13,14,15,16,17,2,3,5,0,0] (by decide)
      {0,1,15,16} {2,3,16,17} {3,4,5,6} {6,7,8,9} {9,10,11,12} {0,12,13,14} (by decide) a b r1 r2 r3 r4

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1806_07720.main := by
  intro rooted diagonal offDiagonal k n m hk hm hmn
  rcases lt_or_eq_of_le hmn with lt | rfl
  · exact offDiagonal k n m hk hm lt
  by_cases k4 : k = 4
  · subst k
    by_cases n6 : m = 6
    · subst m
      have five : RamseyProp 4 5 5 17 := (diagonal 4 5 (by decide) (by decide) (by decide)).1
      constructor
      · exact twenty_from_five five (labeled_to_red_five (labeled_five_of_normalized rooted))
      · intro N hn
        change 20 ≤ N
        by_contra! small
        exact six_lower_bound (by omega) hn
    · exact diagonal 4 m hk hm (Or.inr n6)
  · exact diagonal k m hk hm (Or.inl k4)

end OMA.R_arxiv_1806_07720_R1
