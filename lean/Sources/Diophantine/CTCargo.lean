import DotsCTReceipt
import DotsCTParcel

/-!
# A single measured tame center in the arithmetic packet
The limit is taken on the same ultrafilter as the determinant.
The tame center is a square up to a unit over the characteristic-zero
coefficient ring. It is not assumed nonzero. Its square-root coordinate
is measured by actual local Kummer differences at every fixed height.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve DotsCurve.Center DotsCurve.Center.Receiver Filter
open AstraSelmer CM.AxisPair CM.AxisPair.Solving DotsCT.Ink
open DotsCurve.Horizontal PowerSeries PowerSeries.WithPiTopology
open scoped Classical Topology PowerSeries.WithPiTopology
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {ι:Type} {V:Ultrafilter ι} {g:G}
variable {K:ℕ} {m ε δ:ℚ} {v:ℕ→L} {Z:Points (m:C₂)→+C₂}
variable {h:ι→ℕ} {t:∀i,G→*Multiplicative (I (h i))}
    {Y:∀i,I (h i)→Geom (m:k)} {c:∀i,I (h i)→O} {W:ι→Sheet O}

theorem measured_pair (hh:Tendsto h V atTop)
    (H:∀ᶠ i in V,Parcel m δ g v Z (h i) (t i) (Y i) (c i) (W i))
    {F:Sheet O} (hw:Tendsto W V (𝓝 F))
    {f:Tape} (hf:Tendsto (fun i=>stamp (c i)) V (𝓝 f)) :
    ∃a b,InfinitePair (δ.den:O) (δ.num:O) a b f (constantCoeff F) := by
  let Active (i:ι) : Prop := Parcel m δ g v Z (h i) (t i) (Y i) (c i) (W i)
  have ht (i:ι) : ∃A B wave:I (h i)→O,Active i →
      constantCoeff (W i)=stamp wave ∧ FinitePair (δ.den:O) (δ.num:O) A B (c i) wave := by
    by_cases hi:Active i
    · obtain ⟨a,b,w,p⟩:=Parcel.paired hi
      exact ⟨a,b,w,fun _=>p⟩
    exact ⟨0,0,0,fun h=>False.elim (hi h)⟩
  choose A B wave hp using ht
  have h₁:Tendsto (fun i=>stamp (wave i)) V (𝓝 (constantCoeff F)) := by
    refine (((continuous_constantCoeff Tape).tendsto F).comp hw).congr' ?_
    exact H.mono fun i hi=>(hp i hi).1
  exact existing_pair hh hf h₁ (A:=A) (B:=B) (H.mono fun i hi=>(hp i hi).2)

def up : Tape→+*PowerSeries k := PowerSeries.map (algebraMap O k)

theorem unit_up (x:Tape) (hx:constantCoeff x≠0) : IsUnit (up x) := by
  rw [isUnit_iff_constantCoeff,up,constant_map]
  exact isUnit_iff_ne_zero.mpr (fun h=>hx (by
    apply IsFractionRing.injective O k
    rw [h,map_zero]))

theorem measured_square (hd:δ≠0) (hh:Tendsto h V atTop)
    (H:∀ᶠ i in V,Parcel m δ g v Z (h i) (t i) (Y i) (c i) (W i))
    {F:Sheet O} (hw:Tendsto W V (𝓝 F))
    {f:Tape} (hf:Tendsto (fun i=>stamp (c i)) V (𝓝 f)) :
    ∃u:PowerSeries k,IsUnit u ∧ up (constantCoeff F)=u*up f^2 := by
  obtain ⟨a,b,hp⟩:=measured_pair hh H hw hf
  have hn:(δ.num:O)≠0 := by exact_mod_cast (Rat.num_ne_zero.mpr hd)
  have he:(δ.den:O)≠0 := by exact_mod_cast δ.den_ne_zero
  exact hp.square he hn up unit_up

theorem measured_order (hd:δ≠0) (hh:Tendsto h V atTop)
    (H:∀ᶠ i in V,Parcel m δ g v Z (h i) (t i) (Y i) (c i) (W i))
    {F:Sheet O} (hw:Tendsto W V (𝓝 F))
    {f:Tape} (hf:Tendsto (fun i=>stamp (c i)) V (𝓝 f)) :
    order (up (constantCoeff F))= (2:ℕ) • order (up f) := by
  obtain ⟨u,hu,he⟩:=measured_square hd hh H hw hf
  rw [he,order_mul,order_zero_of_isUnit hu,zero_add,order_pow]

/-- The actual tame row read after passing to the indicated height. -/
def Reads (m:ℚ) (g:G) (v:ℕ→L) (Z:Points (m:C₂)→+C₂)
    (V:Ultrafilter ι) (h:ι→ℕ) (t:∀i,G→*Multiplicative (I (h i)))
    (Y:∀i,I (h i)→Geom (m:k)) (f:Tape) (b:ℕ) : Prop :=
  ∃(p:G→*Multiplicative (I b)) (u:I b→O) (P:I b→Geom (m:k)),
      IsLocallyConstant p ∧ (∀σ∈inertia,p σ=1) ∧ wrap b ∣ f-stamp u ∧
      Shift p P ∧ (∀j,thin m (P j)) ∧
      Encodes (m:=m) g (v b) b p Z P (fun j=>(u j:k)) ∧
      ∀a:ℕ,∀ᶠ i in V,∃e:b≤h i,project (shrink e) (t i)=p ∧
        LocalDiff a (charge (Tr (shrink e) ℤ (table (t i g).toAdd))
          (Tr (shrink e) _ (Y i))) P (fun σ=>shrink e (t i σ).toAdd)

theorem same_center (s:Sample K ε m) (hd:δ≠0) (hg:cyclo 2 g)
    (hv:Compatible g v) (hZ:NormalLog (m:=m) Z)
    (hh:Tendsto h V atTop)
    (H:∀ᶠ i in V,Parcel m δ g v Z (h i) (t i) (Y i) (c i) (W i))
    {d:ℕ} (he:∀ᶠ i in V,edgeOrder (edge (W i))=d) :
    ∃(F:Sheet O) (f:Tape),
      Tendsto W V (𝓝 F) ∧ Tendsto (fun i=>stamp (c i)) V (𝓝 f) ∧
      edgeOrder (edge F)=d ∧
      (∃a b,InfinitePair (δ.den:O) (δ.num:O) a b f (constantCoeff F)) ∧
      (∃u:PowerSeries k,IsUnit u ∧ up (constantCoeff F)=u*up f^2) ∧
      order (up (constantCoeff F))=(2:ℕ) • order (up f) ∧
      ∀b:ℕ,Reads m g v Z V h t Y f b := by
  obtain ⟨F,hF⟩:=sheet_limit V W
  obtain ⟨f,hf⟩:=tape_limit V (fun i=>stamp (c i))
  refine ⟨F,f,hF,hf,stable_grade hF he,measured_pair hh H hF hf,measured_square hd hh H hF hf,
    measured_order hd hh H hF hf,?_⟩
  intro b
  obtain ⟨p,u,P,hp,hp₁,-,hmod,hs,hy,hb,hr⟩:=receipt s hg hv hZ hh t Y c
    (H.mono fun _ hi=>⟨hi.constant,hi.tame⟩) (H.mono fun _ hi=>⟨hi.shift,hi.bound,hi.bill⟩) hf b
  exact ⟨p,u,P,hp,hp₁,hmod,hs,hy,hb,hr⟩

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.measured_pair
#print axioms DotsCT.LocalTwo.Unram.Generator.unit_up
#print axioms DotsCT.LocalTwo.Unram.Generator.measured_square
#print axioms DotsCT.LocalTwo.Unram.Generator.measured_order
#print axioms DotsCT.LocalTwo.Unram.Generator.same_center
end