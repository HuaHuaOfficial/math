import DotsCrossHCycle
import DotsCrossDBare
import DotsCrossHPaired
import DotsCMPulseRows

/-! The true finite rows after forgetting their tame character.
The two omitted slopes have the same, not merely associated, Euler factor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center (cutGroup)
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open AstraSelmer (Quad Cuts)
open G5.AstraFrob (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open CM.AxisPair.Pulse (Test transform inverse_trivial centralProduct mixedProduct FiniteSheet)
open CM.QSeries (Allow allow_zero)
open CM.AxisPair (Fans)
open CM.AxisPair.Facing (Reverse)
open AstraSelmer (Γ)
open G5.AstraOnePlace (Digit TestAt)
open Filter
open scoped Topology DotsCurve.Center.System
namespace Pulse
local notation "K₂" => ℂ_[2]

section General
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n r h:ℕ} [Fact r.Prime] {π π':A→+*ZMod N} {f:Form p N}
    {o:Oriented A f} {e:A→+*ℤ_[2]} {J:Model} {ιc:AA→+*ℂ}
    {R:Reps A N r} {P:Split A r} {z:ClassGroup A→ℤ_[2]}
    {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup A→M h}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {ψ:cutGroup χ→*Multiplicative (M h)}
    {α β δ:ℚ} {G:Geom α β→+K₂} {l:ℤ}
variable [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fact p.Prime] [NeZero N]
variable {S:DyadicAt p π} {D₀:ComplexFrame α β} {c:ℂ} {b₀:ℕ→ℤ} {hN:1<N}

omit [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fact p.Prime] [NeZero N] in
theorem tame_mass (o:Oriented A f) (π':A→+*ZMod N) (ιc:AA→+*ℂ) (J:Model)
    (R:Reps A N r) (P:Split A r) (G:Geom α β→+K₂) :
    bare0 o π' ιc J R P L a G 0 = G (newTrace π' o R P (Triad.read ιc J α β)):=by
  unfold bare0 transform
  rw [Fintype.sum_prod_type,newTrace,map_sum]
  refine Finset.sum_congr rfl (fun i _=>?_)
  rw [_root_.DotsCurve.Center.Receiver.CM.descend,map_sum]
  simp only [Angle.pay,CM.AxisPair.Angle.layer,CM.AxisPair.Hilbert.slice_ideal,Function.comp_apply,
    AddChar.zero_apply,one_mul,one_smul ℤ]
  exact Equiv.sum_comp unitsEquivNeZero
    (fun t:{x:ZMod r // x≠0}=>G (Triad.read ιc J α β (point π' o (P.sublat (R.rep i).val (some t.val)))))

theorem tame_ground (o:Oriented A f) (S₀:DyadicAt p π') (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hp:D₀.Param J hN b₀ c) (hs:CM.AxisPair.Hilbert.ClearAt J N p)
    (ιc:AA→+*ℂ) (hb:Allow N b₀) (hc:r.Coprime N)
    (R:Reps A N r) (P:Split A r) (G:Geom α β→+K₂) :
    bare0 o π' ιc J R P L a G 0 =
      ((Series.pointTrace (E α β) r - 2:ℤ):K₂)*G (oldTrace π' o R (Triad.read ιc J α β)):=by
  rw [tame_mass,Hilbert.old_eigen o S₀ ho hχ hα hβ hab hp hs ιc hb hc,
    map_zsmul,zsmul_eq_mul]

theorem tame_ground_pair (o:Oriented A f) (S₀:DyadicAt p π') (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hp:D₀.Param J hN b₀ c) (hs:CM.AxisPair.Hilbert.ClearAt J N p)
    (ιc:AA→+*ℂ) (hb:Allow N b₀) (hc:r.Coprime N)
    (R:Reps A N r) (P:Split A r) (G:Geom α β→+K₂) :
    centralProduct (bare0 o π' ιc J R P L a G) 0 =
      (((Series.pointTrace (E α β) r - 2:ℤ):K₂)*G (oldTrace π' o R (Triad.read ιc J α β)))^2:=by
  rw [centralProduct,inverse_trivial,tame_ground o S₀ ho hχ hα hβ hab hp hs ιc hb hc,sq]

omit [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fact p.Prime] [NeZero N] in
theorem tame_disk (o:Oriented A f) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (J:Model)
    (R:Reps A N r) (P:Split A r) (G:Geom α β→+K₂) (D:Fibre e o n) (θ:Test n) :
    bare o π ιc J R P L a z G D θ 0 =
      ∑d:CM.Disk A n,θ (coord z d)*G
        (Hilbert.descending o π P ιc J α β (D.orbit (R.rep d.1).val d.2)):=by
  unfold bare transform
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun d _=>?_)
  change (∑t:(ZMod r)ˣ, (θ (coord z d)*(0:Test h) (CM.AxisPair.Angle.addr L a d.1 t)) *
      G (Angle.raised ιc J α β 1 o π R P D (d,t)))=_
  rw [Hilbert.descending,map_sum,Finset.mul_sum]
  simp only [Angle.raised,CM.AxisPair.Angle.deep,AddChar.zero_apply,mul_one,one_smul ℤ]
  exact Equiv.sum_comp unitsEquivNeZero
    (fun t:{x:ZMod r // x≠0}=>θ (coord z d)*G (Triad.read ιc J α β (point π o
      (CM.AxisPair.Hilbert.slice P (D.orbit (R.rep d.1).val d.2) (some t.val)))))

theorem tame_factor (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hp:D₀.Param J hN b₀ c) (hs:CM.AxisPair.Hilbert.ClearAt J N p)
    (ιc:AA→+*ℂ) (hb:Allow N b₀) (hc:r.Coprime N) (hd:2∣N) (h₂:2<r)
    {D:Fibre S.e o n} {B:ℤ_[2]} (T:CM.AxisPair.Ray.Siblings D R z P B) (θ:Test n) (G:Geom α β→+K₂) :
    bare o π ιc J R P L a z G D θ 0 =
      CM.AxisPair.Ray.factor (Series.pointTrace (E α β) r) (θ (red n B)) *
        Ray.observe G (Ray.sum θ (coord z) (Triad.read ιc J α β ∘ D.genuine π R)):=by
  have et:=congrArg (Ray.observe G) (Ray.euler T (Triad.read ιc J α β ∘ D.genuine π R) θ)
  rw [map_smul,smul_eq_mul] at et
  rw [tame_disk,←et]
  simp only [Ray.observe,Ray.sum,map_sum,LinearMap.liftBaseChange_tmul,smul_eq_mul]
  refine Finset.sum_congr rfl (fun d _=>?_)
  rw [Hilbert.disk_eigen ho hd hχ hα hβ hab hp hs ιc hb hc h₂ T d (R.hq _)]
  rfl
end General

variable {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {p N n r h q:ℕ} [NeZero N] [Fact p.Prime] [Fact r.Prime] {f:Form p N}
    {π π':(𝓞 W)→+*ZMod N} {o:Oriented (𝓞 W) f} {S:DyadicAt p π} {χ:Quad ℚ}
    {α β:ℚ} {J:Model} {D₀:ComplexFrame α β} {c:ℂ} {b₀:ℕ→ℤ} {hN:1<N}
    {R:Reps (𝓞 W) N r} {P:Split (𝓞 W) r} {z:ClassGroup (𝓞 W)→ℤ_[2]}
    {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup (𝓞 W)→M h}
    {B:ℤ_[2]} {G:Geom α β→+K₂} {ιc:AA→+*ℂ}

theorem tame_pair (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hp:D₀.Param J hN b₀ c) (hs:CM.AxisPair.Hilbert.ClearAt J N p)
    (ιc:AA→+*ℂ) (hb:Allow N b₀) (hc:r.Coprime N) (hd:2∣N) (h₂:2<r)
    {D:Fibre S.e o n} (T:CM.AxisPair.Ray.Siblings D R z P B) (G:Geom α β→+K₂)
    {θ:Test n} {ζ:AddChar (CM.Tate.R n) K₂} (hn:0<n) (hθ:θ.IsPrimitive) (hζ:ζ.IsPrimitive) :
    bare o π ιc J R P L a z G D θ 0 * bare o π ιc J R P L a z G D θ⁻¹ 0 =
      (2:K₂)^(n+2) * (CM.AxisPair.Ray.factor (Series.pointTrace (E α β) r) (θ (red n B))^2 *
        Ray.paired θ ζ z G (Triad.read ιc J α β ∘ D.genuine π R)):=by
  have hf:CM.AxisPair.Ray.factor (Series.pointTrace (E α β) r) (θ⁻¹ (red n B)) =
      CM.AxisPair.Ray.factor (Series.pointTrace (E α β) r) (θ (red n B)):=by
    rw [AddChar.inv_apply']
    unfold CM.AxisPair.Ray.factor
    rw [inv_inv,sub_right_comm]
  rw [tame_factor ho hχ hα hβ hab hp hs ιc hb hc hd h₂ T θ,
      tame_factor ho hχ hα hβ hab hp hs ιc hb hc hd h₂ T θ⁻¹,hf,Ray.paired,
      ←Ray.gauss_read hn hθ hζ,←Ray.gauss_read hn (CM.AxisPair.Ray.backwards hθ) hζ,
      ←CM.Tate.gauss_pair hn hθ hζ]
  ring

end Pulse
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Pulse.tame_mass
#print axioms DotsLift.CrossPrime.Triad.Pulse.tame_ground
#print axioms DotsLift.CrossPrime.Triad.Pulse.tame_ground_pair
#print axioms DotsLift.CrossPrime.Triad.Pulse.tame_disk
#print axioms DotsLift.CrossPrime.Triad.Pulse.tame_factor
#print axioms DotsLift.CrossPrime.Triad.Pulse.tame_pair
