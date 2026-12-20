import ReciprocalSums.DescentCohomology.CTShore
import ReciprocalSums.DescentCohomology.CTLimitRow

/-! # A fixed quotient of the ramified branch

After projection there is one finite linear transformation on a fixed
finite-dimensional space; the inverse retains its original algebraic
field of definition. The eventual local comparison is on the actual
coarsened address. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.Selmer CM.AxisPair ReciprocalSums.Frobenius Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:ℚ} {n h:ℕ} {Z:Points (m:C)→+C}
    {ζ:A} {u:ZMod (2^n)→CM.Tate.U n} {g:ZMod (2^n)→G}
    {B:Type} [AddCommGroup B] [Fintype B] {V:B→Geom (m:k)}
    {d:B} {f:G} {x:L}
open Filter CM.AxisPair.Solving
open scoped Topology
variable {D:Type} [AddCommGroup D] [Fintype D] {K:ℕ} {ε:ℚ} {b:ℕ}
    {ι:Type} {U:Filter ι} [U.NeBot]

theorem reborn (g:ZMod (2^n)→G) (ζ:A) (q:ZMod (2^n)→+B)
    (f:G) (x:L) (h:ℕ) (d:B) (p:B→O) (i:B) :
    ∃a:A,evaluate2 a=rebuilt g ζ q f x h d p i := by
  refine ⟨∑j,g j (ζ+ζ⁻¹)*(weave f x (2^h) d (fun y=>(p y:k)) (i-q j)).val,?_⟩
  simp only [map_sum,map_mul]
  rfl

theorem letter_isometry :
    Isometry (fun a:O=>toC (algebraMap k L (a:k))) := by
  apply isometry_iff_dist_eq.mpr
  intro a b
  rw [dist_eq_norm,dist_eq_norm,←map_sub,←map_sub,input_norm,←PadicInt.coe_sub,
    PadicInt.norm_coe]

theorem rebuilt_cont (g:ZMod (2^n)→G) (ζ:A) (q:ZMod (2^n)→+B)
    (f:G) (x:L) (h:ℕ) (d:B) (i:B) :
    Continuous (fun p:B→O=>rebuilt g ζ q f x h d p i) := by
  unfold rebuilt weave cluster
  simp only [map_sum,map_mul]
  apply continuous_finsetSum
  intro j _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro t _
  exact continuous_const.mul (letter_isometry.continuous.comp (continuous_apply _))

theorem thin_trace (s:Sample K ε m) (π:B→+D)
    (hV:∀i,thin m (V i)) (j:D) : thin m (Tr π _ V j) := by
  let Y := fun i:B=>if π i=j then V i else 0
  have hz : thin m 0 := by
    unfold thin
    rw [map_zero]
    exact Tube.zero_in (by norm_num)
  have hy (i:B) : thin m (Y i) := by
    dsimp [Y]
    split
    · exact hV i
    · exact hz
  change thin m (∑i,Y i)
  generalize (Finset.univ:Finset B)=S
  induction S using Finset.induction_on with
  | empty => simpa using hz
  | @insert i S h ih =>
    rw [Finset.sum_insert h]
    unfold thin
    rw [map_add]
    exact (Tube.sum (Tube.sample_bound s) (by norm_num) (hy i) ih).1

theorem thin_power (s:Sample K ε m) {t:G→*Multiplicative B} (e:Shift t V)
    (hV:∀i,thin m (V i)) (n:ℕ) :
    Shift t ((2:ℕ)^n • V) ∧ ∀i,thin m (((2:ℕ)^n • V) i) := by
  refine ⟨?_,fun i=>thin_mul s (hV i) n⟩
  intro σ i
  change actHom (m:k) σ ((2:ℕ)^n • V i)=(2:ℕ)^n • V _
  rw [map_nsmul]
  exact congrArg ((2:ℕ)^n • ·) (e σ i)

theorem fixed_row (s:Sample K ε m) (hZ:NormalLog (m:=m) Z)
    {q:ZMod (2^n)→+B} {t:G→*Multiplicative B}
    {Y:ι→B→Geom (m:k)} {c:ι→B→O} {p:B→O}
    (hY:∀ᶠ i in U,Shift t (Y i) ∧ (∀j,thin m (Y i j)) ∧
      Rebuilt m Z (Y i) g ζ q f x h d (c i))
    (hc:Tendsto c U (𝓝 p)) :
    ∃P:B→Geom (m:k), Shift t P ∧ (∀j,thin m (P j)) ∧
      Rebuilt m Z P g ζ q f x h d p ∧
      ∀a:ℕ,∀ᶠ i in U,LocalDiff a (Y i) P (fun σ=>(t σ).toAdd) := by
  choose y hy using reborn g ζ q f x h d p
  have he:∀j,Tendsto (fun i=>Z (local_view m (Y i j))) U (𝓝 (evaluate2 (y j))) := by
    intro j
    rw [hy]
    refine (((rebuilt_cont g ζ q f x h d j).tendsto p).comp hc).congr' ?_
    exact hY.mono fun _ hi=>hi.2.2 j
  obtain ⟨P,hP,hlog,hR⟩:=fixed_transfer s hZ
    (hY.mono fun _ hi=>⟨hi.1,hi.2.1⟩) he
  exact ⟨P,hP,fun i=>(hlog i).1,fun j=>(hy j).symm.trans (hlog j).2.symm,hR⟩

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
