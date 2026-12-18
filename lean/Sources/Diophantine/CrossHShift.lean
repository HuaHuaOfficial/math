import DotsCrossMDescent
import DotsCrossPShift
import DotsCMReversal

/-! The original labels and actual pair transports are unchanged.
The characters act on points of the specified cubic throughout. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center (cutGroup)
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair (Fans derived_both)
open CM.AxisPair.Ray (Law continuous_law)
open CM.Return.Landing (Model)
open AstraSelmer (Quad Cuts Γ)
open G5.AstraFrob (AA)
open NumberField
open scoped Classical Topology TensorProduct nonZeroDivisors

section
variable {W:Type} [Field W] [NumberField W] {p N q:ℕ} [Fact p.Prime] [Fact q.Prime]

def Survives (α β:ℚ) (M:Model) (X:WithEis W p N q) : Prop :=
    ∃ a:ClassGroup (𝓞 W) → ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
      ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+2),
      ∀(ιc:AA→+*ℂ)(F:Type)[Field F][CharZero F](θ:AddChar (ZMod (2^(n+2))) F),
        θ.IsPrimitive → ∑ v, θ (coord a v) ⊗ₜ[ℤ] Triad.read ιc M α β (D.genuine X.πN X.R v)≠0
end

section
variable {A:Type} [CommRing A] {p N q n:ℕ} [Fact p.Prime] {f:Form p N}
    {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)]
    [NeZero N]

theorem in_abelian (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (D:Fibre e o n)
    (R:Reps A N q) (M:Model) (α β:ℚ) (j:CM.Disk A n) :
    AbelianAt χ (Triad.read ιc M α β (D.genuine π R j)) := by
  intro w hw
  exact Triad.fixed_value M α β (derived_both o S ho hχ ιc D R j w hw)
end

namespace Ray
section
variable {α β:ℚ} {χ:Quad ℚ} {n:ℕ} {F:Type*} [Field F] {J:Type} [Fintype J]
    {i:J→ZMod (2^n)} {X:J→Geom α β} {s t:ZMod (2^n)}
    {g h:cutGroup χ} {θ:AddChar (ZMod (2^n)) F}

def Shift (i:J→ZMod (2^n)) (X:J→Geom α β) (g:cutGroup χ) (s:ZMod (2^n)) : Prop :=
  ∃ τ:Equiv.Perm J,∀d:J,i (τ d)=i d+s ∧ move α β g (X d)=X (τ d)

def sum (θ:AddChar (ZMod (2^n)) F) (i:J→ZMod (2^n)) (X:J→Geom α β) :
    F ⊗[ℤ] Geom α β := ∑ d, θ (i d) ⊗ₜ[ℤ] X d

def onTensor (F:Type*) [Field F] (α β:ℚ) (g:cutGroup χ) :
    F ⊗[ℤ] Geom α β →ₗ[ℤ] F ⊗[ℤ] Geom α β :=
  TensorProduct.map (LinearMap.id : F→ₗ[ℤ]F) (move α β g).toIntLinearMap

omit [Fintype J] in
theorem Shift.compose (hg:Shift i X g s) (hh:Shift i X h t) : Shift i X (g*h) (s+t) := by
  obtain ⟨u,hu⟩ := hg
  obtain ⟨v,hv⟩ := hh
  refine ⟨v.trans u,?_⟩
  intro d
  change i (u (v d))=_ ∧ move α β (g*h) (X d)=X (u (v d))
  rw [(hu _).1,(hv _).1,move_mul,(hv _).2,(hu _).2]
  exact ⟨by abel,rfl⟩

theorem Shift.eigen (hg:Shift i X g s) (θ:AddChar (ZMod (2^n)) F) :
    onTensor F α β g (sum θ i X)=θ (-s) • sum θ i X := by
  obtain ⟨u,hu⟩ := hg
  unfold sum
  rw [map_sum,←Equiv.sum_comp u (fun d => θ (i d) ⊗ₜ[ℤ] X d),Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  change θ (i d) ⊗ₜ[ℤ] (move α β g (X d))=θ (-s) • θ (i (u d)) ⊗ₜ[ℤ] X (u d)
  rw [(hu d).1,(hu d).2,TensorProduct.smul_tmul',smul_eq_mul,←AddChar.map_add_eq_mul]
  rw [show -s+(i d+s)=i d by abel]

end

variable {A:Type} [CommRing A] [IsDedekindDomain A]
   {p N q:ℕ} {f:Form p N} {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N}
   {P:Reps A N q} {χ:Quad ℚ} {g:cutGroup χ} {ιc:AA→+*ℂ}
   {a:ClassGroup A→ℤ_[2]} {b:ℤ_[2]} {α β:ℚ} {M:Model}

theorem law_shift (h:Law ιc o e π P a g b) (M:Model) (α β:ℚ)
    {n:ℕ} (D:Fibre e o n) :
    Shift (coord (n:=n) a) (Triad.read ιc M α β ∘ D.genuine π P) g (red n b) := by
  obtain ⟨τ,hτ⟩ := h n D
  exact ⟨τ,fun d => ⟨(hτ d).1,Triad.move_value M α β (hτ d).2⟩⟩

variable {W:Type} [Field W] [NumberField W] [Fact p.Prime] [Fact q.Prime]

def Detected (α β:ℚ) (M:Model) (X:WithEis W p N q) (ιc:AA→+*ℂ)
    (a:ClassGroup (𝓞 W)→ℤ_[2]) (r:cutGroup χ→ℤ_[2]) : Prop :=
  ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+2),
    let Y := Triad.read ιc M α β ∘ D.genuine X.πN X.R
    (∀v,AbelianAt χ (Y v)) ∧
    ∀(F:Type)[Field F][CharZero F](θ:AddChar (ZMod (2^(n+2))) F),
      θ.IsPrimitive →
      let v := sum θ (coord a) Y
      v≠0 ∧ ∀g:cutGroup χ,onTensor F α β g v=θ (-(red (n+2) (r g))) • v

theorem detected [Algebra.IsQuadraticExtension ℤ (𝓞 W)] [NeZero N]
    (X:WithEis W p N q) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1) (h:Survives α β M X) (ιc:AA→+*ℂ) :
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ r:cutGroup χ→ℤ_[2],Continuous r ∧ (∀g t,r (g*t)=r g+r t) ∧
      (∀g,Law ιc X.o X.S.e X.πN X.R a g (r g)) ∧ Detected α β M X ιc a r := by
  obtain ⟨a,ha,k,hk⟩ := h
  obtain ⟨r,hr,hadd,hl⟩ := continuous_law X.o X.S ho hχ ιc X.R X.even hu X.odd ha
  refine ⟨a,ha,r,hr,hadd,hl,k,?_⟩
  intro n hn
  obtain ⟨D,hD⟩ := hk n hn
  exact ⟨D,Triad.in_abelian X.o X.S ho hχ ιc D X.R M α β,fun F _ _ θ hθ =>
    ⟨hD ιc F θ hθ,fun g => (law_shift (hl g) M α β D).eigen θ⟩⟩

end Ray
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.in_abelian
#print axioms DotsLift.CrossPrime.Triad.Ray.Shift.compose
#print axioms DotsLift.CrossPrime.Triad.Ray.Shift.eigen
#print axioms DotsLift.CrossPrime.Triad.Ray.law_shift
#print axioms DotsLift.CrossPrime.Triad.Ray.detected
