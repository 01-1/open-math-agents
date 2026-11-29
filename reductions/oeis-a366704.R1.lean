import OMAStatements.S_oeis_a366704

/-!
# The four-row strip recurrence for Knecht's triangular sphinx frames

STATUS: PARTIAL. Craig Knecht conjectured the two residue-class formulas and
supplied the underlying data. Huber, Knecht, Trump and Ziff studied exact sphinx
tilings and infinite polyad constructions; see OEIS A366704 and
https://doi.org/10.1103/PhysRevResearch.6.013227.

Each strip state below is an incoming two-column mask, ordered by its numeric
value. Bits 2v+e-1 in each column mark row v=0,1,2,3 and centroid parity e=1,2.
The strip constructions are computed from the registered copiesAt. The kernel
checks their equality with the finite state transition table, its five-term
matrix identity, and the resulting order-sixteen recurrence for products of
three entries. The source-to-three-strip cut and the direct finite source counts
are the two remaining hypotheses.
-/


namespace KnechtSphinx

private abbrev State := Fin 343
private def transitions : Array (List State) := #[
  [163, 173, 217, 225, 246, 252, 295, 306, 342],
  [],
  [],
  [],
  [],
  [338, 340],
  [175, 227, 254, 308, 337],
  [],
  [170, 222, 249, 303, 330],
  [],
  [],
  [175, 227, 254, 308],
  [],
  [],
  [],
  [],
  [172, 224, 251, 305],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [24, 44, 45, 90, 91, 109, 110, 181, 183, 184, 190, 191],
  [],
  [],
  [],
  [144],
  [],
  [135],
  [1, 2],
  [],
  [],
  [],
  [],
  [51],
  [],
  [],
  [],
  [120],
  [],
  [49],
  [],
  [51],
  [],
  [],
  [0],
  [46, 148, 155, 199, 206, 231, 238, 272, 279],
  [],
  [339, 341],
  [],
  [],
  [],
  [],
  [173, 225, 252, 306],
  [],
  [],
  [],
  [],
  [],
  [72, 95, 123, 188, 212, 219],
  [],
  [167, 179],
  [51, 74],
  [],
  [],
  [78],
  [24, 97, 107],
  [],
  [],
  [1],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [333],
  [],
  [],
  [],
  [138],
  [],
  [],
  [],
  [6],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [335],
  [],
  [],
  [],
  [140],
  [],
  [],
  [],
  [8],
  [],
  [],
  [],
  [],
  [],
  [],
  [268, 329],
  [],
  [],
  [163, 217, 246, 295],
  [],
  [154, 205, 237, 278],
  [],
  [],
  [],
  [258, 264, 319, 325],
  [12, 13],
  [],
  [],
  [],
  [],
  [56],
  [],
  [],
  [],
  [],
  [],
  [56],
  [],
  [11],
  [56],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [156, 207, 239, 280],
  [],
  [],
  [56],
  [],
  [],
  [],
  [],
  [14],
  [],
  [],
  [],
  [],
  [],
  [158, 209, 241, 282],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [286, 287],
  [],
  [],
  [],
  [],
  [300],
  [],
  [],
  [],
  [],
  [],
  [300],
  [],
  [285],
  [],
  [],
  [],
  [300],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [300],
  [],
  [],
  [],
  [],
  [288],
  [26, 27],
  [],
  [],
  [],
  [],
  [64],
  [],
  [],
  [],
  [124],
  [],
  [64],
  [],
  [25],
  [64, 80],
  [],
  [],
  [82],
  [48, 101, 113],
  [],
  [],
  [64],
  [],
  [],
  [],
  [],
  [28],
  [],
  [],
  [],
  [29],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [31],
  [117, 118],
  [],
  [],
  [],
  [],
  [128],
  [],
  [],
  [],
  [],
  [],
  [128],
  [],
  [116],
  [125],
  [],
  [65],
  [],
  [67],
  [],
  [],
  [32],
  [128],
  [],
  [],
  [],
  [],
  [86],
  [103, 115],
  [],
  [],
  [33],
  [],
  [],
  [128],
  [],
  [],
  [],
  [],
  [119],
  [],
  [],
  [],
  [],
  [],
  [],
  [37],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [128],
  [],
  [],
  [69],
  [],
  [41],
  [],
  [105, 119],
  [],
  [45],
  [],
  [],
  [48]]

private def neighbors (s : State) : List State := transitions[s.val]?.getD []

private def paths : ℕ → State → Multiset State
  | 0,s => {s}
  | n+1,s => (↑(neighbors s) : Multiset State).bind (paths n)

private def advance (v : State → ℤ) (s : State) : ℤ := ((↑(neighbors s) : Multiset State).map v).sum

private def walk (n : ℕ) (s t : State) : ℤ := (advance^[n]) (fun u => if u=t then 1 else 0) s


private def Short (f : ℕ → ℤ) : Prop :=
  ∀ k, f k + 8 * f (k+2) + f (k+4) = 5 * f (k+1) + 5 * f (k+3)

end KnechtSphinx
namespace KnechtSphinx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bags : ∀ s : State, paths 6 s + 8 • paths 12 s + paths 18 s = 5 • paths 9 s + 5 • paths 15 s := by decide +kernel

private theorem eval_paths (n : ℕ) (v : State → ℤ) (s : State) : ((paths n s).map v).sum = (advance^[n]) v s := by
  induction n generalizing s with
  | zero => simp [paths]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [paths, advance, Multiset.map_bind, Multiset.sum_bind, ih]

private theorem seed (v : State → ℤ) (s : State) :
    (advance^[6]) v s + 8 * (advance^[12]) v s + (advance^[18]) v s = 5 * (advance^[9]) v s + 5 * (advance^[15]) v s := by
  have h := congrArg (fun m : Multiset State => (m.map v).sum) (bags s)
  change _ = _ at h
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.sum_add, Multiset.sum_nsmul, eval_paths, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact h

theorem walk_short (s t : State) (b : ℕ) (hb : 6 ≤ b) : Short (fun j => walk (b + 3*j) s t) := by
  intro k
  let v : State → ℤ := fun u => if u = t then 1 else 0
  have h := seed ((advance^[b+3*k-6]) v) s
  simp only [← Function.iterate_add_apply] at h
  rw [show 6+(b+3*k-6) = b+3*k by omega,
      show 9+(b+3*k-6) = b+3*(k+1) by omega,
      show 12+(b+3*k-6) = b+3*(k+2) by omega,
      show 15+(b+3*k-6) = b+3*(k+3) by omega,
      show 18+(b+3*k-6) = b+3*(k+4) by omega] at h
  exact h

end KnechtSphinx
namespace KnechtSphinx
open OMA.S_oeis_a366704
private def masks : Array ℕ := #[
  0, 1, 4, 5, 6, 7, 12, 14, 15, 16, 17, 24, 25,
  28, 29, 30, 31, 48, 49, 56, 57, 60, 61, 62, 63, 192,
  193, 196, 197, 204, 206, 207, 224, 225, 228, 229, 230, 231, 236,
  238, 239, 240, 241, 248, 249, 252, 253, 254, 255, 259, 262, 263,
  275, 279, 283, 286, 287, 307, 311, 315, 318, 319, 451, 454, 455,
  483, 486, 487, 499, 503, 507, 510, 511, 1036, 1037, 1048, 1049, 1052,
  1053, 1228, 1229, 1244, 1245, 1260, 1261, 1276, 1277, 1307, 1311, 1592, 1593,
  1596, 1597, 1851, 1854, 1855, 3086, 3087, 3102, 3103, 3278, 3279, 3310, 3311,
  3326, 3327, 3596, 3597, 3608, 3609, 3612, 3613, 3788, 3789, 3820, 3821, 3832,
  3833, 3836, 3837, 3855, 3867, 3870, 3871, 4047, 4079, 4091, 4094, 4095, 4144,
  4145, 4148, 4156, 4158, 4159, 4208, 4209, 4212, 4220, 4222, 4223, 4403, 4407,
  4467, 4471, 6368, 6369, 6372, 6373, 6374, 6375, 6380, 6382, 6383, 6384, 6385,
  6396, 6398, 6399, 6627, 6630, 6631, 6643, 6647, 7230, 7231, 7294, 7295, 7404,
  7405, 7416, 7417, 7420, 7421, 7675, 7679, 7740, 7741, 7804, 7805, 7999, 8063,
  12344, 12345, 12348, 12349, 12603, 12606, 12607, 14384, 14385, 14388, 14389, 14396, 14398,
  14399, 14432, 14433, 14436, 14437, 14438, 14439, 14444, 14446, 14447, 14448, 14449, 14460,
  14462, 14463, 14643, 14646, 14647, 14691, 14694, 14695, 14707, 14711, 15420, 15421, 15468,
  15469, 15480, 15481, 15484, 15485, 15739, 15743, 49376, 49377, 49380, 49381, 49382, 49383,
  49388, 49390, 49391, 49392, 49393, 49404, 49406, 49407, 49635, 49638, 49639, 49651, 49655,
  50412, 50413, 50424, 50425, 50428, 50429, 50683, 50687, 52462, 52463, 52478, 52479, 52972,
  52973, 52984, 52985, 52988, 52989, 53231, 53243, 53246, 53247, 57536, 57537, 57540, 57541,
  57542, 57543, 57548, 57550, 57551, 57552, 57553, 57564, 57566, 57567, 57584, 57585, 57592,
  57593, 57596, 57597, 57598, 57599, 57795, 57798, 57799, 57811, 57815, 57843, 57847, 57851,
  57854, 57855, 58572, 58573, 58584, 58585, 58588, 58589, 58843, 58847, 59128, 59129, 59132,
  59133, 59387, 59390, 59391, 60622, 60623, 60638, 60639, 61132, 61133, 61144, 61145, 61148,
  61149, 61391, 61403, 61406, 61407, 61680, 61681, 61684, 61692, 61694, 61695, 61939, 61943,
  64766, 64767, 65276, 65277, 65535]
private def mask (s : State) : ℕ := masks[s.val]?.getD 0

/-- Encode planar triple-centroid coordinates by four rows, two parities per row. -/
private def tileBits (p : Finset Point) : ℕ :=
  ∑ c ∈ p, 2^(8*(c.1.toNat/3)+2*(c.2.toNat/3)+(c.1.toNat%3-1))

/-- Physical placements in rows 0..3 that first meet column 0, generated from the actual sphinx. -/
private def physicalTiles : Finset ℕ :=
  let anchors := (Finset.range 9).product (Finset.range 12)
  anchors.biUnion (fun p => ((copiesAt ((p.1 : ℤ), (p.2 : ℤ))).filter (fun t =>
    (∀ c ∈ t, 0 ≤ c.1 ∧ c.1 < 9 ∧ 0 ≤ c.2 ∧ c.2 < 12) ∧ ∃ c ∈ t, c.1 < 3)).image tileBits)

private def compactTiles : List ℕ := [287, 1055, 1148, 4220, 15880, 15904, 63520, 63616, 66311, 67100, 67331, 67352, 265244, 268400, 269324, 269408, 407584, 790024, 920584, 923680, 1060976, 1077296, 1630336, 3160096, 3682336, 3694720, 12640384, 14729344]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem physical_tiles_checked : physicalTiles = compactTiles.toFinset := by decide +kernel

/-- Fill the first available bit of the leftmost strip column. -/
private def fill (tiles : Finset ℕ) : ℕ → ℕ → Multiset ℕ
  | 0,s => if s%256=255 then {s/256} else 0
  | n+1,s =>
    if s%256=255 then {s/256} else
    let i := ((List.range 8).find? (fun i => !s.testBit i)).getD 8
    (tiles.val.filter (fun t => t.testBit i ∧ (s &&& t) = 0)).bind
      (fun t => fill tiles n (s ||| t))

private def physicalAdvance (v : ℕ → ℤ) (s : ℕ) : ℤ :=
  ((fill physicalTiles 8 s).map v).sum

private def physicalWalk (n s t : ℕ) : ℤ :=
  (physicalAdvance^[n]) (fun u => if u = t then 1 else 0) s

set_option maxRecDepth 12000 in
private theorem transition_checked : ∀ s : State,
    fill compactTiles.toFinset 8 (mask s) = ((↑(neighbors s):Multiset State).map mask) := by decide +kernel

private def locate : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,lo,_,_ => lo
  | n+1,lo,hi,x =>
    let mid := (lo+hi)/2
    if masks[mid]?.getD 0 < x then locate n (mid+1) hi x else locate n lo mid x

private theorem mask_inverse : ∀ s : State, locate 9 0 343 (mask s) = s.val := by decide +kernel

private theorem masks_injective : Function.Injective mask := by
  intro s t h
  exact Fin.ext ((mask_inverse s).symm.trans ((congrArg (locate 9 0 343) h).trans (mask_inverse t)))

private theorem intertwines (v : ℕ → ℤ) (s : State) :
    physicalAdvance v (mask s) = advance (v ∘ mask) s := by
  simp only [physicalAdvance, physical_tiles_checked, transition_checked, Multiset.map_map, advance]

theorem physical_agrees (n : ℕ) (s t : State) : physicalWalk n (mask s) (mask t) = walk n s t := by
  let v : ℕ → ℤ := fun u => if u=mask t then 1 else 0
  have iter (k : ℕ) : ((physicalAdvance^[k]) v) ∘ mask = (advance^[k]) (v ∘ mask) := by
    induction k with
    | zero => simp only [Function.iterate_zero, id_eq]
    | succ k ih =>
      ext s
      simp only [Function.iterate_succ_apply', Function.comp_apply]
      rw [intertwines, ih]
  have v_eq : v ∘ mask = (fun u => if u=t then (1:ℤ) else 0) := by
    ext u
    simp [v, masks_injective.eq_iff]
  exact congrFun ((iter n).trans (congrArg (advance^[n]) v_eq)) s

end KnechtSphinx
namespace KnechtSphinx
open scoped BigOperators
private def coeff : Fin 17 → ℤ := ![1, -45, 792, -7425, 42053, -154080, 380394, -648450, 773520, -648450, 380394, -154080, 42053, -7425, 792, -45, 1]
private def Long (f : ℕ → ℤ) : Prop := ∀ k, ∑ i : Fin 17, coeff i * f (k + i.val) = 0
private theorem windows {f : ℕ → ℤ} (h : Short f) (k : ℕ) :
  f (k + 4) = (-1) * f k + (5) * f (k + 1) + (-8) * f (k + 2) + (5) * f (k + 3) ∧
  f (k + 5) = (-5) * f k + (24) * f (k + 1) + (-35) * f (k + 2) + (17) * f (k + 3) ∧
  f (k + 6) = (-17) * f k + (80) * f (k + 1) + (-112) * f (k + 2) + (50) * f (k + 3) ∧
  f (k + 7) = (-50) * f k + (233) * f (k + 1) + (-320) * f (k + 2) + (138) * f (k + 3) ∧
  f (k + 8) = (-138) * f k + (640) * f (k + 1) + (-871) * f (k + 2) + (370) * f (k + 3) ∧
  f (k + 9) = (-370) * f k + (1712) * f (k + 1) + (-2320) * f (k + 2) + (979) * f (k + 3) ∧
  f (k + 10) = (-979) * f k + (4525) * f (k + 1) + (-6120) * f (k + 2) + (2575) * f (k + 3) ∧
  f (k + 11) = (-2575) * f k + (11896) * f (k + 1) + (-16075) * f (k + 2) + (6755) * f (k + 3) ∧
  f (k + 12) = (-6755) * f k + (31200) * f (k + 1) + (-42144) * f (k + 2) + (17700) * f (k + 3) ∧
  f (k + 13) = (-17700) * f k + (81745) * f (k + 1) + (-110400) * f (k + 2) + (46356) * f (k + 3) ∧
  f (k + 14) = (-46356) * f k + (214080) * f (k + 1) + (-289103) * f (k + 2) + (121380) * f (k + 3) ∧
  f (k + 15) = (-121380) * f k + (560544) * f (k + 1) + (-756960) * f (k + 2) + (317797) * f (k + 3) ∧
  f (k + 16) = (-317797) * f k + (1467605) * f (k + 1) + (-1981832) * f (k + 2) + (832025) * f (k + 3) := by
  have e4 : f (k + 4) = (-1) * f k + (5) * f (k + 1) + (-8) * f (k + 2) + (5) * f (k + 3) := by
    have r := h k
    omega
  have e5 : f (k + 5) = (-5) * f k + (24) * f (k + 1) + (-35) * f (k + 2) + (17) * f (k + 3) := by
    have r := h (k + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e6 : f (k + 6) = (-17) * f k + (80) * f (k + 1) + (-112) * f (k + 2) + (50) * f (k + 3) := by
    have r := h (k + 2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e7 : f (k + 7) = (-50) * f k + (233) * f (k + 1) + (-320) * f (k + 2) + (138) * f (k + 3) := by
    have r := h (k + 3)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e8 : f (k + 8) = (-138) * f k + (640) * f (k + 1) + (-871) * f (k + 2) + (370) * f (k + 3) := by
    have r := h (k + 4)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e9 : f (k + 9) = (-370) * f k + (1712) * f (k + 1) + (-2320) * f (k + 2) + (979) * f (k + 3) := by
    have r := h (k + 5)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e10 : f (k + 10) = (-979) * f k + (4525) * f (k + 1) + (-6120) * f (k + 2) + (2575) * f (k + 3) := by
    have r := h (k + 6)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e11 : f (k + 11) = (-2575) * f k + (11896) * f (k + 1) + (-16075) * f (k + 2) + (6755) * f (k + 3) := by
    have r := h (k + 7)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e12 : f (k + 12) = (-6755) * f k + (31200) * f (k + 1) + (-42144) * f (k + 2) + (17700) * f (k + 3) := by
    have r := h (k + 8)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e13 : f (k + 13) = (-17700) * f k + (81745) * f (k + 1) + (-110400) * f (k + 2) + (46356) * f (k + 3) := by
    have r := h (k + 9)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e14 : f (k + 14) = (-46356) * f k + (214080) * f (k + 1) + (-289103) * f (k + 2) + (121380) * f (k + 3) := by
    have r := h (k + 10)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e15 : f (k + 15) = (-121380) * f k + (560544) * f (k + 1) + (-756960) * f (k + 2) + (317797) * f (k + 3) := by
    have r := h (k + 11)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  have e16 : f (k + 16) = (-317797) * f k + (1467605) * f (k + 1) + (-1981832) * f (k + 2) + (832025) * f (k + 3) := by
    have r := h (k + 12)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    omega
  exact ⟨e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩
set_option maxHeartbeats 3000000 in
private theorem triple {f g h : ℕ → ℤ} (hf : Short f) (hg : Short g) (hh : Short h) :
    Long (fun j => f j * g j * h j) := by
  intro k
  obtain ⟨f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := windows hf k
  obtain ⟨g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := windows hg k
  obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := windows hh k
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, coeff, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  rw [f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  ring
theorem long_products {ι : Type} [Fintype ι] (w : ι → ℤ) (f g h : ι → ℕ → ℤ)
    (hf : ∀ t, Short (f t)) (hg : ∀ t, Short (g t)) (hh : ∀ t, Short (h t)) :
    Long (fun k => ∑ t, w t * (f t k * g t k * h t k)) := by
  intro k
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t ht
  have e := triple (hf t) (hg t) (hh t) k
  calc
    _ = w t * ∑ i : Fin 17, coeff i * (f t (k+i.val) * g t (k+i.val) * h t (k+i.val)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 0 := by rw [e, mul_zero]

theorem unique {f g : ℕ → ℤ} (hf : Long f) (hg : Long g) (h : ∀ j < 16, f j = g j) : ∀ j, f j = g j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j < 16
    · exact h j small
    obtain ⟨k,rfl⟩ : ∃ k, j=k+16 := ⟨j-16,by omega⟩
    have e := hf k
    have d := hg k
    rw [Fin.sum_univ_castSucc] at e d
    have c : coeff (Fin.last 16)=1 := by decide
    have eq : (∑ i : Fin 16, coeff i.castSucc * f (k + i.val)) =
        ∑ i : Fin 16, coeff i.castSucc * g (k + i.val) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih (k+i.val) (by omega)]
    simp only [c, Fin.val_last, Fin.val_castSucc, one_mul] at e d
    omega

theorem long_affine (a b : ℤ) : Long (fun j => a * (j : ℤ) + b) := by
  intro k
  simp [coeff, Fin.sum_univ_succ, Nat.cast_add]
  ring

end KnechtSphinx

namespace KnechtSphinx
open OMA.S_oeis_a366704

/-- One choice of three incoming/outgoing pairs in the four-row strips. -/
private structure Term where
  multiplicity : ℕ
  left₁ : State
  right₁ : State
  left₂ : State
  right₂ : State
  left₃ : State
  right₃ : State

private def value (e : Term) (j : ℕ) : ℤ :=
  (e.multiplicity : ℤ) * (physicalWalk j (mask e.left₁) (mask e.right₁) *
    physicalWalk j (mask e.left₂) (mask e.right₂) * physicalWalk j (mask e.left₃) (mask e.right₃))

private def contraction : Prop := ∃ d : ℕ, ∃ e : Fin d → Term, ∀ n : ℕ, 20 ≤ n →
  (a n : ℤ) = ∑ t, value (e t) (n-14)

private theorem residue (geometry : contraction) (n : ℕ) (hn : 20 ≤ n) :
    Long (fun j => (a (n+3*j) : ℤ)) := by
  obtain ⟨d, e, eq⟩ := geometry
  have h := long_products (fun t => ((e t).multiplicity : ℤ))
    (fun t k => walk ((n-14)+3*k) (e t).left₁ (e t).right₁)
    (fun t k => walk ((n-14)+3*k) (e t).left₂ (e t).right₂)
    (fun t k => walk ((n-14)+3*k) (e t).left₃ (e t).right₃)
    (fun t => walk_short _ _ _ (by omega))
    (fun t => walk_short _ _ _ (by omega))
    (fun t => walk_short _ _ _ (by omega))
  convert h using 1
  funext j
  rw [eq _ (by omega)]
  rw [show n+3*j-14 = n-14+3*j by omega]
  simp only [value, physical_agrees]

theorem source_of_frames (geometry : contraction)
    (one : ∀ k : ℕ, k ≤ 22 → a (3*k+1) = 180*k+216)
    (two : ∀ k : ℕ, k ≤ 21 → a (3*k+2) = 144) :
    (∀ k : ℕ, a (3*k+2) = 144) ∧ (∀ k : ℕ, a (3*k+1) = 180*k+216) := by
  constructor
  · intro k
    by_cases hk : k < 6
    · exact two k (by omega)
    obtain ⟨j,rfl⟩ : ∃ j, k = j + 6 := ⟨k-6,by omega⟩
    have aff : Long (fun _ => (144 : ℤ)) := by simpa using long_affine 0 144
    have eq := unique (residue geometry 20 (by decide)) aff (by
      intro j hj
      exact_mod_cast (show a (20+3*j) = 144 by
        rw [show 20+3*j = 3*(j+6)+2 by omega]
        exact two _ (by omega))) j
    change (a (20+3*j) : ℤ) = 144 at eq
    rw [show 3*(j+6)+2 = 20+3*j by omega]
    exact_mod_cast eq
  · intro k
    by_cases hk : k < 7
    · exact one k (by omega)
    obtain ⟨j,rfl⟩ : ∃ j, k = j+7 := ⟨k-7,by omega⟩
    have eq := unique (residue geometry 22 (by decide)) (long_affine 180 1476) (by
      intro j hj
      rw [show 22+3*j = 3*(j+7)+1 by omega, one _ (by omega)]
      push_cast
      ring) j
    change (a (22+3*j) : ℤ) = 180*(j:ℤ)+1476 at eq
    rw [show 3*(j+7)+1 = 22+3*j by omega]
    zify
    linarith

end KnechtSphinx
namespace OMA.R_oeis_a366704_R1
open OMA.S_oeis_a366704 KnechtSphinx

/-- Removing three four-row strips leaves fixed corner weights for every width ≥20. -/
def H1 : Prop :=
  ∃ d : ℕ, ∃ w : Fin d → ℕ, ∃ l r : Fin d → Fin 3 → Fin 343, ∀ n : ℕ, 20 ≤ n →
    (a n : ℤ) = ∑ t, (w t : ℤ) * (physicalWalk (n-14) (mask (l t 0)) (mask (r t 0)) *
      physicalWalk (n-14) (mask (l t 1)) (mask (r t 1)) *
      physicalWalk (n-14) (mask (l t 2)) (mask (r t 2)))

/-- The finite initial and recurrence-determining widths, all at most 67. -/
def H2 : Prop := (∀ k : ℕ, k ≤ 22 → a (3*k+1) = 180*k+216) ∧
    (∀ k : ℕ, k ≤ 21 → a (3*k+2) = 144)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366704.main := by
  intro h1 h2
  obtain ⟨d,w,l,r,h⟩ := h1
  apply source_of_frames _ h2.1 h2.2
  exact ⟨d,fun t => ⟨w t,l t 0,r t 0,l t 1,r t 1,l t 2,r t 2⟩,h⟩

end OMA.R_oeis_a366704_R1
