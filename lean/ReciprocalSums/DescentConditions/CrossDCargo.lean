import ReciprocalSums.DescentConditions.CrossDParcel
import ReciprocalSums.DescentCohomology.CTCargo

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Dyadic CM.Return.Landing
open CM.AxisPair.Angle (address Pair layer inertia_quiet)
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.CrossDyad.Node
open ReciprocalSums.Frobenius
open ReciprocalSums.OnePlace (Digit)
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
variable {α β:ℚ}

namespace Pulse
open Filter PowerSeries PowerSeries.WithPiTopology CM.AxisPair CM.AxisPair.Solving
open scoped Topology PowerSeries.WithPiTopology
local notation "k" => ℚ_[2]
local notation "C₂" => ℂ_[2]
variable {ι:Type} {V:Ultrafilter ι} {g:G}
variable {δ:ℚ} {v:ℕ→L} {Z:Points (α:C₂) (β:C₂)→+C₂}
variable {h:ι→ℕ} {t:∀i,G→*Multiplicative (ReciprocalSums.DescentCohomology.Ink.I (h i))}
    {Y:∀i,ReciprocalSums.DescentCohomology.Ink.I (h i)→Geom (α:k) (β:k)} {c:∀i,ReciprocalSums.DescentCohomology.Ink.I (h i)→O} {W:ι→Sheet O}

theorem measured_pair (hh:Tendsto h V atTop)
    (H:∀ᶠ i in V,Parcel α β δ g v Z (h i) (t i) (Y i) (c i) (W i))
    {F:Sheet O} (hw:Tendsto W V (𝓝 F))
    {f:Tape} (hf:Tendsto (fun i=>stamp (c i)) V (𝓝 f)) :
    ∃a b,InfinitePair (δ.den:O) (countNum (β/α) δ (Disk.root α)) a b f (constantCoeff F) := by
  let Active (i:ι) : Prop := Parcel α β δ g v Z (h i) (t i) (Y i) (c i) (W i)
  have ht (i:ι) : ∃A B wave:ReciprocalSums.DescentCohomology.Ink.I (h i)→O,Active i →
      constantCoeff (W i)=stamp wave ∧ FinitePair (δ.den:O) (countNum (β/α) δ (Disk.root α)) A B (c i) wave := by
    by_cases hi:Active i
    · obtain ⟨a,b,w,p⟩:=Parcel.paired hi
      exact ⟨a,b,w,fun _=>p⟩
    exact ⟨0,0,0,fun h=>False.elim (hi h)⟩
  choose A B wave hp using ht
  have h₁:Tendsto (fun i=>stamp (wave i)) V (𝓝 (constantCoeff F)) := by
    refine (((continuous_constantCoeff Tape).tendsto F).comp hw).congr' ?_
    exact H.mono fun i hi=>(hp i hi).1
  exact existing_pair hh hf h₁ (A:=A) (B:=B) (H.mono fun i hi=>(hp i hi).2)

theorem measured_square (hkey:Disk.Key α) (hd:δ≠0) (hh:Tendsto h V atTop)
    (H:∀ᶠ i in V,Parcel α β δ g v Z (h i) (t i) (Y i) (c i) (W i))
    {F:Sheet O} (hw:Tendsto W V (𝓝 F))
    {f:Tape} (hf:Tendsto (fun i=>stamp (c i)) V (𝓝 f)) :
    ∃u:PowerSeries k,IsUnit u ∧ up (constantCoeff F)=u*up f^2 := by
  obtain ⟨a,b,hp⟩:=measured_pair hh H hw hf
  have hn₁:(δ.num:O)≠0 := by exact_mod_cast (Rat.num_ne_zero.mpr hd)
  have hn₂ : Disk.root α≠0 := fun h=>hkey.nonzero (by rw [h];rfl)
  have hn₃ : (price (grade (β/α)):O)≠0 := by exact_mod_cast (price_odd (grade (β/α))).pos.ne'
  have hn : countNum (β/α) δ (Disk.root α) ≠0 := mul_ne_zero (mul_ne_zero hn₃ hn₂) hn₁
  have he:(δ.den:O)≠0 := by exact_mod_cast δ.den_ne_zero
  exact hp.square he hn up unit_up

theorem measured_order (hkey:Disk.Key α) (hd:δ≠0) (hh:Tendsto h V atTop)
    (H:∀ᶠ i in V,Parcel α β δ g v Z (h i) (t i) (Y i) (c i) (W i))
    {F:Sheet O} (hw:Tendsto W V (𝓝 F))
    {f:Tape} (hf:Tendsto (fun i=>stamp (c i)) V (𝓝 f)) :
    order (up (constantCoeff F))= (2:ℕ) • order (up f) := by
  obtain ⟨u,hu,he⟩:=measured_square hkey hd hh H hw hf
  rw [he,order_mul,order_zero_of_isUnit hu,zero_add,order_pow]

theorem same_center (hkey:Disk.Key α) (hd:δ≠0)
    (hh:Tendsto h V atTop)
    (H:∀ᶠ i in V,Parcel α β δ g v Z (h i) (t i) (Y i) (c i) (W i))
    {d:ℕ} (he:∀ᶠ i in V,edgeOrder (edge (W i))=d) :
    ∃(F:Sheet O) (f:Tape),
      Tendsto W V (𝓝 F) ∧ Tendsto (fun i=>stamp (c i)) V (𝓝 f) ∧
      edgeOrder (edge F)=d ∧
      (∃a b,InfinitePair (δ.den:O) (countNum (β/α) δ (Disk.root α)) a b f (constantCoeff F)) ∧
      (∃u:PowerSeries k,IsUnit u ∧ up (constantCoeff F)=u*up f^2) ∧
      order (up (constantCoeff F))=(2:ℕ) • order (up f) := by
  obtain ⟨F,hF⟩:=sheet_limit V W
  obtain ⟨f,hf⟩:=tape_limit V (fun i=>stamp (c i))
  refine ⟨F,f,hF,hf,stable_grade hF he,measured_pair hh H hF hf,measured_square hkey hd hh H hF hf,
    measured_order hkey hd hh H hF hf⟩

end Pulse
end ReciprocalSums.CrossPrime.Triad
end
