import ReciprocalSums.Analysis.DyadicTails.Cell
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open OAI.Problem337 OAI.Problem337.Vaughan
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical
noncomputable section
namespace ReciprocalSums.Analysis.DyadicTails
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Interval partition of (V,N], with an independent period on each piece. -/
structure Grid (N V : ℕ) where
  J : ℕ
  a : Fin J → ℕ
  b : Fin J → ℕ
  q : Fin J → ℕ
  lo : ∀ i, min V N ≤ a i
  ab : ∀ i, a i ≤ b i
  hi : ∀ i, b i ≤ N
  pos : ∀ i, 0 < q i
  loc : ℕ → Fin J
  cover : ∀ n ∈ Ioc V N, ∀ i, n ∈ Ioc (a i) (b i) ↔ loc n = i

namespace Grid
variable {N V : ℕ} (G : Grid N V)
def single (N V q : ℕ) (hq : 0 < q) : Grid N V where
  J := 1
  a := fun _ => min V N
  b := fun _ => N
  q := fun _ => q
  lo := fun _ => le_rfl
  ab := fun _ => min_le_right _ _
  hi := fun _ => le_rfl
  pos := fun _ => hq
  loc := fun _ => 0
  cover := by
    intro n hn i
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hn
    exact iff_of_true (mem_Ioc.mpr ⟨lt_of_le_of_lt (min_le_left _ _) ha,hb⟩) (Subsingleton.elim _ _)

def Fits : Prop := (∑ i, (G.q i:ℝ)) ≤ Real.sqrt (R N)
def key (n : ℕ) : Σ i : Fin G.J, ZMod (G.q i) := ⟨G.loc n,n⟩
def cell (k : Σ i : Fin G.J, ZMod (G.q i)) :=
  (Ioc V N).filter (fun n => G.key n = k)

def project (f : ℕ → ℂ) (n : ℕ) :=
  if n ∈ Ioc V N then avg N (G.cell (G.key n)) f else f n

theorem member {n : ℕ} (hn : n ∈ Ioc V N) : n ∈ G.cell (G.key n) := mem_filter.mpr ⟨hn,rfl⟩

variable (f : ℕ → ℂ)
theorem cell_bound (hf : ∀ n ∈ Ioc V N, ‖f n‖ ≤ 1) (k) :
    ‖avg N (G.cell k) f‖ ≤ 1 := avg_bound _ _ _ fun n hn => hf n (mem_filter.mp hn).1

def piece (hf : ∀ n ∈ Ioc V N, ‖f n‖ ≤ 1) (i : Fin G.J) : Piece N where
  a := G.a i
  b := G.b i
  ab := G.ab i
  hi := G.hi i
  q := G.q i
  pos := G.pos i
  tag := fun x => avg N (G.cell ⟨i,x⟩) f
  bound := fun x => G.cell_bound f hf ⟨i,x⟩

theorem row (hb : G.Fits) (hf : ∀ n ∈ Ioc V N, ‖f n‖ ≤ 1) :
    ReciprocalSums.Analysis.CorrelationEstimates.Row N V (G.project f) := by
  refine ⟨?_,G.J,G.piece f hf,hb,?_⟩
  · intro n hn
    rw [project,ite_eq_left hn]
    exact G.cell_bound f hf _
  · intro n hn
    have hN := (mem_Ioc.mp hn).2
    unfold approxSum
    by_cases h : V < n
    · have h' := mem_Ioc.mpr ⟨h,hN⟩
      rw [sum_eq_single (G.loc n),ite_eq_left h,project,ite_eq_left h']
      · exact ite_eq_left ((G.cover n h' (G.loc n)).mpr rfl)
      · intro i _ hi
        have he := mt (G.cover n h' i).mp (Ne.symm hi)
        exact ite_eq_right he
      · simp
    · rw [ite_eq_right h]
      refine sum_eq_zero fun i _ => ?_
      have he : n ∉ Ioc (G.a i) (G.b i) := by
        intro ha
        have := G.lo i
        have := (mem_Ioc.mp ha).1
        omega
      exact ite_eq_right he

theorem preserve : moment N (Ioc V N) (G.project f) = moment N (Ioc V N) f := by
  let S := Ioc V N
  have h (n : ℕ) (hn : n ∈ S) : G.key n ∈ S.image G.key := mem_image_of_mem G.key hn
  unfold moment
  rw [←sum_fiberwise_of_maps_to h,←sum_fiberwise_of_maps_to h (fun n => (weight N n:ℂ)*f n)]
  refine sum_congr rfl fun k _ => ?_
  refine Eq.trans ?_ (avg_exact N (G.cell k) f)
  unfold mass
  rw [Complex.ofReal_sum,Finset.sum_mul]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  rw [project,ite_eq_left hn,he]

def ConstantOn (u : ℕ → ℂ) : Prop :=
  ∀ n ∈ Ioc V N, ∀ m ∈ Ioc V N, G.key m = G.key n → u m = u n

theorem shift (u : ℕ → ℂ) (hu : G.ConstantOn u) :
    G.project (f+u) = G.project f + u := by
  funext n
  simp only [project,Pi.add_apply]
  split
  · rename_i h
    exact avg_shift _ _ f _ (u n) ⟨n,G.member h⟩ (fun m hm =>
      congrArg (f m + ·) (hu n h m (mem_filter.mp hm).1 (mem_filter.mp hm).2))
  · rfl
end Grid
end ReciprocalSums.Analysis.DyadicTails
