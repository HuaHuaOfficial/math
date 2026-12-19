import ReciprocalSums.LocalOperators.Colony
import ReciprocalSums.DescentCohomology.CTQuay
import ReciprocalSums.Descent.QuadraticPairs.Tangent
import ReciprocalSums.LocalOperators.BeamTag
import ReciprocalSums.Descent.LocalPlaces

/-! The same compressed geometric cocycles restrict to the
actual local clock, by the chosen embedding. The place where they vanish
is kept as a separate field. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.Selmer Filter
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {K:Type} [Field K] [CharZero K] {n e:ℕ} {p:Polynomial (Store n)}
    {m:ℚ} {s v:Γ K→ℕ} {B:Set (Γ K)} {F:K→+*k₂} {X:Tape (m:K) p}
    {I:Type} [AddCommGroup I] {a:I→AdjoinRoot p} {w:Γ k₂→I}

namespace Strict
variable (h:Strict (m:K) s v B F p e X) (F':K→+*k₂)

def atSite (g:Γ k₂):Tangent (AdjoinRoot p) (m:k₂) e :=
  AddMonoidHom.mk' (fun x:AdjoinRoot p=> (⟨place m F' (X (resGal F' g) x),by
    change (2:ℕ)^e • place m F' _=0
    rw [←map_nsmul,h.capped,map_zero]⟩:Vect (m:k₂) e))
    (fun x y=>Subtype.ext (by
      change place m F' (X _ (x+y))=place m F' _+place m F' _
      rw [map_add,map_add]))

theorem atSite_apply (g:Γ k₂) (x:AdjoinRoot p):
    (h.atSite F' g x).val=place m F' (X (resGal F' g) x):=rfl

theorem atSite_strict : h.atSite F=0:=by
  funext g
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change (h.atSite F g x).val=0
  rw [h.atSite_apply,h.strict,AddMonoidHom.zero_apply,map_zero]

theorem atSite_near {J:Type} [Fintype J] (b:Module.Basis J O (AdjoinRoot p)):
    Loc (h.atSite F'):=by
  intro g
  have hn (j:J):∀ᶠ f in 𝓝 g, X (resGal F' f) (b j)=X (resGal F' g) (b j):=
    (h.continuousAt (b j)).pre (resGal F').continuous g
  filter_upwards [eventually_all.mpr hn] with f hf
  apply ReciprocalSums.EllipticCurves.Tower.Binary.Duo.unique b
  intro j
  apply Subtype.ext
  rw [h.atSite_apply,h.atSite_apply,hf]

theorem atSite_one {J:Type} [Fintype J] (b:Module.Basis J O (AdjoinRoot p))
    (hm:(m:k₂)≠0) (hl:(m:k₂)≠1) (ha:Wave e a) (hw:Hand w)
    (he:∀g,a (w g)=phase p s v (resGal F' g)):
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hm hl ha hw) (h.atSite F'):=by
  refine ⟨h.atSite_near F' b,fun g f=>?_⟩
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change (h.atSite F' (g*f) x).val=(h.atSite F' g x).val+
    act (m:k₂) g (h.atSite F' f (a (w g)*x)).val
  rw [h.atSite_apply,h.atSite_apply,h.atSite_apply,map_mul,h.rule,map_add,place_act,he]

end Strict
end ReciprocalSums.DescentCohomology.Radial
end

/-! Read the two genuine local clocks in opposite
directions. Specializing the T coordinate by the same dyadic unit as
in the signed table is exact; the U coordinate is not inverted alone. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center Filter
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {n k e r:ℕ} {p:ArithmeticFiber n} {Q:Lens p} {m:ℚ}
    {χ:Quad ℚ} {S:Finset ℕ} {u:Oˣ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k₂} {b₀:GI}
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {θ₀:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:(cutField χ).fixingSubgroup→*Digit (height r)} {s:(cutField χ).fixingSubgroup}
    {ψ₀:cutGroup χ→*Digit (height r)}

def gauge (ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup)
    (θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) (ψ:(cutField χ).fixingSubgroup→*Digit (height r))
    (u:Oˣ) (n:ℕ) (F':cutField χ→+*k₂) (σ:Γ k₂):Lens.Address n (height r):=
  (PadicInt.toZModPow (n+1) (u.val*(θ (ρ (resGal F' σ))).toAdd),
    (ψ (ρ (resGal F' σ))).toAdd)

def realGauge (hs:Splits χ) (b₀:GI) (θ₀:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) (ψ₀:cutGroup χ→*Digit (height r)) (u:Oˣ) (n:ℕ)
    (σ:Γ k₂):Lens.Address n (height r):=
  (combine (branchMap hs b₀ ((shave (n+1)).comp ((ReciprocalSums.OnePlace.scale u.val).comp θ₀)))
    (branchMap hs b₀ ψ₀) σ).toAdd

theorem equal_gauges (he:Intertwines i ρ) {a₀:GI} (ha:Aligned i F a₀)
    (hb:χ b₀=χ a₀) (hs:Splits χ)
    (ht':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→θ x=θ₀ y)
    (hψ':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→ψ x=ψ₀ y)
    (u:Oˣ) (n:ℕ):
    gauge ρ θ r ψ u n F=realGauge hs b₀ θ₀ r ψ₀ u n:=by
  let z:cutGroup χ:=⟨b₀⁻¹*a₀,by
    change χ (b₀⁻¹*a₀)=1
    rw [map_mul,map_inv,hb,inv_mul_cancel]⟩
  funext σ
  let w:cutGroup χ:=⟨send b₀ σ,cut_send hs b₀ σ⟩
  let x:=ρ (resGal F σ)
  let y:cutGroup χ:=⟨send a₀ σ,cut_send hs a₀ σ⟩
  have hw:x.val=y.val:=(ha.restrict he σ).symm
  have hz:w=z*y*z⁻¹:=by
    apply Subtype.ext
    change b₀⁻¹*resGal (Rat.castHom k₂) σ*b₀=
      b₀⁻¹*a₀*(a₀⁻¹*resGal (Rat.castHom k₂) σ*a₀)*(b₀⁻¹*a₀)⁻¹
    group
  have h₁:θ x=θ₀ w:=by
    rw [ht' x y hw,hz,map_mul,map_mul,map_inv,mul_comm (θ₀ z),mul_assoc,mul_inv_cancel,mul_one]
  have h₂:ψ x=ψ₀ w:=by
    rw [hψ' x y hw,hz,map_mul,map_mul,map_inv,mul_comm (ψ₀ z),mul_assoc,mul_inv_cancel,mul_one]
  change (PadicInt.toZModPow (n+1) (u.val*(θ x).toAdd),(ψ x).toAdd)=
    (PadicInt.toZModPow (n+1) (u.val*(θ₀ w).toAdd),(ψ₀ w).toAdd)
  rw [h₁,h₂]

theorem opposite_gauges (he:Intertwines i ρ) (ha:Aligned i F b₀) (hf:F≠F')
    (hs:Splits χ) (ht:Visible (cutField χ).fixingSubgroup S θ) (hψ:Signed r s ψ)
    (ht':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→θ x=θ₀ y) (hψ':∀(x:(cutField χ).fixingSubgroup)(y:cutGroup χ),x.val=y.val→ψ x=ψ₀ y)
    (u:Oˣ) (n:ℕ) (σ:Γ k₂):
    gauge ρ θ r ψ u n F' σ+realGauge hs b₀ θ₀ r ψ₀ u n σ=0:=by
  obtain ⟨b,hb⟩:=align i F'
  let z:=b⁻¹*b₀
  have hz:z∉(cutField χ).fixingSubgroup:=by
    rw [cut_fixing]
    change χ (b⁻¹*b₀)≠1
    rw [map_mul,map_inv,Ne,inv_mul_eq_one]
    exact (ha.sign hb hf).symm
  let w:cutGroup χ:=⟨send b₀ σ,cut_send hs b₀ σ⟩
  let x:=ρ (resGal F σ)
  let y:=ρ (resGal F' σ)
  have hw:x.val=w.val:=(ha.restrict he σ).symm
  have hxy:y.val=z*x.val*z⁻¹:=by
    dsimp only [y,x,z]
    rw [←ha.restrict he,←hb.restrict he]
    group
  have h₁:(θ y).toAdd= -(θ₀ w).toAdd:=by
    rw [ht.2.2.1 z hz x y hxy,ht' x w hw];rfl
  have h₂:(ψ y).toAdd= -(ψ₀ w).toAdd:=by
    rw [hψ.2.2.2 z hz x y hxy,hψ' x w hw];rfl
  change (PadicInt.toZModPow (n+1) (u.val*(θ y).toAdd),(ψ y).toAdd)+
    (PadicInt.toZModPow (n+1) (u.val*(θ₀ w).toAdd),(ψ₀ w).toAdd)=0
  rw [h₁,h₂,mul_neg,map_neg]
  exact neg_add_cancel ((PadicInt.toZModPow (n+1) (u.val*(θ₀ w).toAdd),(ψ₀ w).toAdd):
    Lens.Address n (height r))

theorem switch_hand {I:Type} [AddCommGroup I] {f g:Γ k₂→I}
    (hg:Hand g) (ho:∀σ,f σ+g σ=0):Hand f:=by
  have he:f=fun σ=> -g σ:=funext fun σ=>eq_neg_of_add_eq_zero_left (ho σ)
  rw [he]
  obtain ⟨t,ht⟩:=hg.high
  exact ⟨fun σ=>(hg.near σ).mono fun τ h=>congrArg Neg.neg h,
    fun σ τ=>by rw [hg.add,neg_add_rev,add_comm],t,fun σ=>by rw [smul_neg,ht,neg_zero]⟩

theorem gauge_wave (Q:Lens p) (u:Oˣ)
    (ht:(2:Q.space k)^e∣(1+AdjoinRoot.root (Q.raised k))^(2^r:ℕ)-1):
    Wave e (Q.unbeam u k r):=⟨Q.unbeam_origin u k r,Q.unbeam_law u ht⟩

theorem gauge_phase (Q:Lens p) (u:Oˣ) (k:ℕ) (hh:n+1≤height r) (σ:Γ k₂):
    Q.unbeam u k (height r) (gauge ρ θ r ψ u n F' σ)=
      phase (Q.raised k) (project (qθ ρ θ r)) (project (ψ.comp ρ)) (resGal F' σ):=
  Q.unbeam_actual u hh (θ (ρ (resGal F' σ))).toAdd (ψ (ρ (resGal F' σ))).toAdd

theorem gauge_one (hm:(m:k₂)≠0) (hl:(m:k₂)≠1) (hh:n+1≤height r)
    (ha:Wave e (Q.unbeam u k (height r)))
    (hw:Hand (gauge ρ θ r ψ u n F'))
    {B:Set (Γ (cutField χ))} {X:Tape (m:cutField χ) (Q.raised k)}
    (hx:Strict (m:cutField χ) (project (qθ ρ θ r)) (project (ψ.comp ρ)) B F (Q.raised k) e X):
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hm hl ha hw) (hx.atSite F'):=by
  obtain ⟨b⟩:=Q.register k
  exact hx.atSite_one F' b hm hl ha hw (gauge_phase Q u k hh)

end ReciprocalSums.DescentCohomology.Radial
end
