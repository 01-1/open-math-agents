import OMAReductions.R_oeis_a033919_R1

/-!
For k ≡ 1 (mod 4) below 78557, check all exponents from 0 through 20.
The two hypotheses retain the candidate list below and split it at 40000.
The kernel evaluates the coverage check in blocks of 256. Primality in
the search uses trial division up to the square root.
-/

namespace OMA.R_oeis_a033919_R1_H1_R1

/-- The retained candidates after screening the small exponents. -/
private def remaining : List ℕ := [
  353, 773, 829, 901, 1433, 1501, 1553, 1913, 1921, 1937, 2069, 2117,
  2297, 2417, 2449, 2477, 2777, 2837, 2869, 2897, 2929, 3181, 3289, 3797,
  3889, 4105, 5033, 5101, 5213, 5297, 5333, 5521, 5821, 5897, 5929, 5933,
  6121, 6421, 6529, 6709, 6781, 6889, 7013, 7141, 7253, 7309, 7381, 7793,
  7913, 7937, 7957, 7969, 8161, 8329, 8477, 8701, 8893, 8957, 9049, 9161,
  9385, 9649, 9721, 9833, 9889, 9981, 10141, 10181, 10381, 10489, 10517, 10613,
  10741, 10913, 10973, 10997, 11093, 11185, 11213, 11357, 11437, 11477, 11753, 11821,
  11989, 12053, 12061, 12137, 12169, 12229, 12301, 12677, 13037, 13109, 13133, 13577,
  13733, 13973, 14033, 14057, 14101, 14129, 14197, 14237, 14269, 14297, 14341, 14537,
  14573, 14657, 14717, 14909, 14957, 15173, 15289, 15301, 15421, 15797, 15889, 15949,
  15953, 16097, 16193, 16321, 16397, 16457, 16577, 16717, 16741, 16789, 16817, 16849,
  16909, 17041, 17141, 17293, 17513, 17629, 17645, 17761, 17809, 18077, 18121, 18317,
  18421, 18833, 18893, 19081, 19157, 19193, 19249, 19381, 19621, 20029, 20149, 20177,
  20209, 20273, 20369, 20401, 20509, 20521, 20557, 20605, 20753, 20789, 21173, 21181,
  21229, 21241, 21257, 21289, 21293, 21341, 21349, 21421, 21529, 21661, 21893, 22193,
  22217, 22237, 22249, 22601, 22721, 22741, 22937, 22973, 23029, 23093, 23149, 23209,
  23221, 23761, 23813, 24169, 24241, 24257, 24289, 24317, 24877, 24893, 24953, 25073,
  25373, 25501, 25681, 25877, 26029, 26057, 26093, 26209, 26213, 26273, 26297, 26365,
  26393, 26717, 26777, 27169, 27289, 27349, 27437, 27461, 27653, 27781, 27857, 27977,
  28125, 28189, 28229, 28253, 28313, 28321, 28381, 28433, 28457, 28741, 28817, 28825,
  28921, 28981, 29153, 29161, 29209, 29333, 29417, 29489, 29777, 29837, 29929, 29977,
  30001, 30197, 30409, 30413, 30581, 30901, 31097, 31153, 31277, 31369, 31397, 31429,
  31433, 31493, 31681, 31793, 31825, 31849, 31877, 32161, 32269, 32341, 32449, 32513,
  32597, 32633, 32641, 32821, 32873, 32881, 33185, 33653, 33661, 33665, 33673, 33845,
  33893, 33913, 33941, 34009, 34261, 34313, 34381, 34429, 34477, 34553, 34561, 34613,
  34681, 34781, 34789, 34877, 35041, 35161, 35177, 35237, 35353, 35461, 35573, 35617,
  35633, 35657, 35693, 35701, 35873, 36109, 36137, 36161, 36173, 36361, 36529, 36721,
  36833, 36889, 36937, 36953, 37217, 37441, 37549, 37561, 37621, 37657, 37693, 37729,
  37957, 37973, 38033, 38093, 38261, 38281, 38401, 38477, 38509, 38513, 38521, 38569,
  38633, 38657, 38777, 38821, 38873, 38933, 38981, 39121, 39133, 39353, 39373, 39541,
  39557, 39589, 39721, 39953, 39989, 40073, 40141, 40193, 40253, 40265, 40277, 40313,
  40433, 40493, 40501, 40549, 40553, 40613, 40669, 40733, 41057, 41089, 41165, 41321,
  41453, 41573, 41693, 42061, 42113, 42169, 42257, 42293, 42325, 42353, 42437, 42473,
  42649, 42745, 42853, 42881, 43081, 43189, 43273, 43301, 43337, 43349, 43613, 43669,
  43697, 43733, 43801, 43853, 44041, 44077, 44089, 44149, 44221, 44345, 44453, 44461,
  44477, 44537, 44597, 44657, 44705, 44717, 44729, 45065, 45197, 45365, 45457, 45497,
  45593, 45617, 45649, 45677, 45685, 45701, 45709, 45901, 46021, 46141, 46153, 46157,
  46193, 46261, 46309, 46353, 46405, 46465, 46549, 46577, 46609, 46697, 46921, 46937,
  47017, 47209, 47269, 47273, 47333, 47477, 47689, 47717, 47749, 47809, 47813, 47857,
  47893, 48061, 48073, 48109, 48313, 48709, 48713, 48769, 48833, 48893, 48961, 49097,
  49201, 49381, 49577, 49669, 49697, 49853, 49981, 50041, 50057, 50165, 50237, 50393,
  50461, 50581, 50609, 50753, 50777, 50945, 51061, 51169, 51173, 51245, 51273, 51301,
  51377, 51553, 51661, 51769, 51773, 51841, 52009, 52021, 52129, 52517, 52597, 52621,
  52817, 52913, 53041, 53149, 53161, 53177, 53213, 53257, 53281, 53329, 53381, 53457,
  53509, 53513, 53657, 53777, 53813, 53837, 53869, 53933, 53941, 54001, 54061, 54109,
  54169, 54257, 54301, 54589, 54617, 54721, 54781, 54833, 54857, 54889, 55037, 55061,
  55129, 55133, 55265, 55277, 55489, 55501, 55565, 55877, 55909, 55949, 56153, 56209,
  56213, 56281, 56285, 56293, 56453, 56513, 56633, 56717, 56993, 57001, 57097, 57121,
  57153, 57277, 57361, 57377, 57469, 57505, 57565, 57781, 57833, 57925, 57953, 58013,
  58021, 58217, 58237, 58441, 58573, 58621, 58789, 58817, 58861, 58973, 59461, 59569,
  59717, 59729, 59753, 59809, 59957, 59989, 60113, 60169, 60293, 60317, 60325, 60413,
  60497, 60737, 60793, 60797, 60961, 60973, 60977, 60989, 61009, 61017, 61021, 61037,
  61069, 61073, 61081, 61085, 61141, 61201, 61277, 61309, 61369, 61613, 61757, 61913,
  61921, 61981, 61997, 62029, 62093, 62153, 62177, 62389, 62597, 62705, 62761, 62821,
  62929, 63169, 63173, 63201, 63241, 63257, 63317, 63421, 63425, 63541, 63649, 63817,
  63857, 64013, 64069, 64081, 64133, 64217, 64249, 64261, 64265, 64433, 64441, 64477,
  64529, 64669, 64769, 64853, 64865, 65033, 65089, 65153, 65449, 65749, 65813, 65869,
  65933, 66053, 66181, 66421, 66485, 66557, 66653, 66769, 66785, 66797, 66949, 67021,
  67073, 67129, 67261, 67309, 67373, 67381, 67493, 67637, 67777, 67861, 67921, 67997,
  68029, 68041, 68117, 68281, 68305, 68389, 68477, 68613, 68633, 68689, 68777, 68821,
  69049, 69089, 69109, 69121, 69137, 69173, 69361, 69509, 69557, 69593, 69709, 69941,
  69949, 70009, 70021, 70157, 70321, 70381, 70489, 70549, 70553, 70561, 70733, 70985,
  71041, 71101, 71209, 71273, 71401, 71489, 71573, 71749, 71809, 71837, 71881, 71889,
  72121, 72133, 72181, 72229, 72233, 72301, 72317, 72709, 72841, 72901, 72953, 73025,
  73189, 73193, 73201, 73225, 73253, 73313, 73373, 73397, 73517, 73653, 73681, 73729,
  73757, 73793, 73801, 73877, 73981, 74065, 74105, 74237, 74269, 74273, 74297, 74453,
  74573, 74689, 74821, 75017, 75233, 75317, 75353, 75377, 75409, 75437, 75445, 75481,
  75557, 75605, 75629, 75797, 75833, 75841, 75893, 75917, 76013, 76061, 76201, 76261,
  76277, 76321, 76349, 76613, 76781, 76861, 76877, 76969, 77041, 77157, 77213, 77273,
  77297, 77329, 77333, 77341, 77389, 77521, 77597, 77701, 77777, 77989, 78289, 78349,
  78357, 78473]

private def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p.sqrt - 1)).all (fun d => p % d != 0)

private theorem trialPrime_sound {p : ℕ} (hp : trialPrime p = true) : p.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  refine Nat.prime_def_le_sqrt.mpr ⟨hp.1, fun d h₂ hroot hd => ?_⟩
  have hm : d ∈ List.range' 2 (p.sqrt - 1) := List.mem_range'_1.mpr (by omega)
  simpa [Nat.mod_eq_zero_of_dvd hd] using hp.2 d hm

private def smallWitness (k : ℕ) : Bool :=
  (List.range 21).any fun m => trialPrime (k + 2 ^ m)

private def screenedBlock (b : ℕ) : Bool :=
  (List.range 256).all fun i =>
    let j := 256 * b + i
    (decide (19639 ≤ j) || smallWitness (4 * j + 1)) || remaining.contains (4 * j + 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock0 : screenedBlock 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock1 : screenedBlock 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock2 : screenedBlock 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock3 : screenedBlock 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock4 : screenedBlock 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock5 : screenedBlock 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock6 : screenedBlock 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock7 : screenedBlock 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock8 : screenedBlock 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock9 : screenedBlock 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock10 : screenedBlock 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock11 : screenedBlock 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock12 : screenedBlock 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock13 : screenedBlock 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock14 : screenedBlock 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock15 : screenedBlock 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock16 : screenedBlock 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock17 : screenedBlock 17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock18 : screenedBlock 18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock19 : screenedBlock 19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock20 : screenedBlock 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock21 : screenedBlock 21 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock22 : screenedBlock 22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock23 : screenedBlock 23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock24 : screenedBlock 24 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock25 : screenedBlock 25 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock26 : screenedBlock 26 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock27 : screenedBlock 27 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock28 : screenedBlock 28 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock29 : screenedBlock 29 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock30 : screenedBlock 30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock31 : screenedBlock 31 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock32 : screenedBlock 32 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock33 : screenedBlock 33 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock34 : screenedBlock 34 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock35 : screenedBlock 35 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock36 : screenedBlock 36 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock37 : screenedBlock 37 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock38 : screenedBlock 38 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock39 : screenedBlock 39 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock40 : screenedBlock 40 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock41 : screenedBlock 41 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock42 : screenedBlock 42 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock43 : screenedBlock 43 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock44 : screenedBlock 44 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock45 : screenedBlock 45 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock46 : screenedBlock 46 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock47 : screenedBlock 47 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock48 : screenedBlock 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock49 : screenedBlock 49 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock50 : screenedBlock 50 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock51 : screenedBlock 51 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock52 : screenedBlock 52 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock53 : screenedBlock 53 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock54 : screenedBlock 54 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock55 : screenedBlock 55 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock56 : screenedBlock 56 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock57 : screenedBlock 57 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock58 : screenedBlock 58 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock59 : screenedBlock 59 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock60 : screenedBlock 60 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock61 : screenedBlock 61 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock62 : screenedBlock 62 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock63 : screenedBlock 63 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock64 : screenedBlock 64 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock65 : screenedBlock 65 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock66 : screenedBlock 66 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock67 : screenedBlock 67 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock68 : screenedBlock 68 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock69 : screenedBlock 69 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock70 : screenedBlock 70 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock71 : screenedBlock 71 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock72 : screenedBlock 72 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock73 : screenedBlock 73 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock74 : screenedBlock 74 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock75 : screenedBlock 75 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock76 : screenedBlock 76 = true := by decide +kernel

private theorem checkedBlocks (b : Fin 77) : screenedBlock b = true := by
  have h := b.isLt
  change screenedBlock b.val = true
  generalize he : b.val = i at h ⊢
  interval_cases i
  · exact checkedBlock0
  · exact checkedBlock1
  · exact checkedBlock2
  · exact checkedBlock3
  · exact checkedBlock4
  · exact checkedBlock5
  · exact checkedBlock6
  · exact checkedBlock7
  · exact checkedBlock8
  · exact checkedBlock9
  · exact checkedBlock10
  · exact checkedBlock11
  · exact checkedBlock12
  · exact checkedBlock13
  · exact checkedBlock14
  · exact checkedBlock15
  · exact checkedBlock16
  · exact checkedBlock17
  · exact checkedBlock18
  · exact checkedBlock19
  · exact checkedBlock20
  · exact checkedBlock21
  · exact checkedBlock22
  · exact checkedBlock23
  · exact checkedBlock24
  · exact checkedBlock25
  · exact checkedBlock26
  · exact checkedBlock27
  · exact checkedBlock28
  · exact checkedBlock29
  · exact checkedBlock30
  · exact checkedBlock31
  · exact checkedBlock32
  · exact checkedBlock33
  · exact checkedBlock34
  · exact checkedBlock35
  · exact checkedBlock36
  · exact checkedBlock37
  · exact checkedBlock38
  · exact checkedBlock39
  · exact checkedBlock40
  · exact checkedBlock41
  · exact checkedBlock42
  · exact checkedBlock43
  · exact checkedBlock44
  · exact checkedBlock45
  · exact checkedBlock46
  · exact checkedBlock47
  · exact checkedBlock48
  · exact checkedBlock49
  · exact checkedBlock50
  · exact checkedBlock51
  · exact checkedBlock52
  · exact checkedBlock53
  · exact checkedBlock54
  · exact checkedBlock55
  · exact checkedBlock56
  · exact checkedBlock57
  · exact checkedBlock58
  · exact checkedBlock59
  · exact checkedBlock60
  · exact checkedBlock61
  · exact checkedBlock62
  · exact checkedBlock63
  · exact checkedBlock64
  · exact checkedBlock65
  · exact checkedBlock66
  · exact checkedBlock67
  · exact checkedBlock68
  · exact checkedBlock69
  · exact checkedBlock70
  · exact checkedBlock71
  · exact checkedBlock72
  · exact checkedBlock73
  · exact checkedBlock74
  · exact checkedBlock75
  · exact checkedBlock76

private theorem tested {j : ℕ} (hj : j < 19639) :
    (∃ m ≤ 20, (4 * j + 1 + 2 ^ m).Prime) ∨ 4 * j + 1 ∈ remaining := by
  let b : Fin 77 := ⟨j / 256, by omega⟩
  have h := List.all_eq_true.mp (checkedBlocks b) (j % 256)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hindex : 256 * b.val + j % 256 = j := by
    dsimp [b]
    omega
  simp only [hindex, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (hbig | hsmall) | hremaining
  · omega
  · obtain ⟨m, hrange, hm⟩ := List.any_eq_true.mp hsmall
    exact Or.inl ⟨m, Nat.lt_succ_iff.mp (List.mem_range.mp hrange), trialPrime_sound hm⟩
  · exact Or.inr (List.contains_iff_mem.mp hremaining)

/-- The smaller retained candidates. -/
def H1 : Prop := ∀ k ∈ remaining, k < 40000 → ∃ m : ℕ, (k + 2 ^ m).Prime

/-- The larger retained candidates. -/
def H2 : Prop := ∀ k ∈ remaining, 40000 ≤ k → ∃ m : ℕ, (k + 2 ^ m).Prime

theorem main : H1 → H2 → OMA.R_oeis_a033919_R1.H1 := by
  intro hlo hhi k hmod hbound
  have heq : 4 * (k / 4) + 1 = k := by omega
  rcases tested (j := k / 4) (by omega) with h | h
  · obtain ⟨m, _, hp⟩ := h
    exact ⟨m, heq ▸ hp⟩
  · rw [heq] at h
    by_cases hk : k < 40000
    · exact hlo k h hk
    · exact hhi k h (by omega)

end OMA.R_oeis_a033919_R1_H1_R1
