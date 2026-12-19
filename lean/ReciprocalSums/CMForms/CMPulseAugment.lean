import ReciprocalSums.CMForms.CMPulseMaster
import ReciprocalSums.Descent.SplitPrimes.Cycle
import ReciprocalSums.Descent.SplitPrimes.Moment

/-! Augment the actual auxiliary slope axis, before
interpreting any finite sheet. At the original conductor the mark
is reversed; at each higher conductor it is the unaltered one. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n r h:ℕ} [Fact r.Prime] {π π':A→+*ZMod N} {f:Form p N}
    {o:Oriented A f} {e:A→+*ℤ_[2]} {J:Model} {ιc:AA→+*ℂ}
    {R:Reps A N r} {P:Split A r} {z:ClassGroup A→ℤ_[2]}
    {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup A→M h}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {ψ:cutGroup χ→*Multiplicative (M h)}
    {m δ:ℚ} {hm:m≠0} {hl:m≠1} {G:Geom m→+K₂} {l:ℤ}
variable [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fact p.Prime] [NeZero N]
open Velu UpperHalfPlane QSeries ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders
open scoped TensorProduct nonZeroDivisors
variable {S:DyadicAt p π} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {b₀:ℕ→ℤ} {hN:1<N}

theorem inverse_trivial : (0:Test h)⁻¹=0:=by
  ext t
  rw [AddChar.inv_apply,AddChar.zero_apply,AddChar.zero_apply]

omit [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fact p.Prime] [NeZero N] in
theorem tame_mass (o:Oriented A f) (π':A→+*ZMod N) (ιc:AA→+*ℂ) (J:Model)
    (R:Reps A N r) (P:Split A r) (G:Geom m→+K₂) :
    bare0 o π' ιc J R P L a G 0 = G (newTrace π' o R P (read ιc J m)):=by
  unfold bare0 transform
  rw [Fintype.sum_prod_type,newTrace,map_sum]
  refine Finset.sum_congr rfl (fun i _=>?_)
  rw [_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.descend,map_sum]
  simp only [Angle.pay,Angle.layer,Hilbert.slice_ideal,Function.comp_apply,
    AddChar.zero_apply,one_mul,one_smul ℤ]
  exact Equiv.sum_comp unitsEquivNeZero
    (fun t:{x:ZMod r // x≠0}=>G (read ιc J m (point π' o (P.sublat (R.rep i).val (some t.val)))))

theorem tame_ground (o:Oriented A f) (S₀:DyadicAt p π') (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param J m hN b₀ V c) (hs:Hilbert.ClearAt J N p)
    (ιc:AA→+*ℂ) (hb:Allow N b₀) (hc:r.Coprime N)
    (R:Reps A N r) (P:Split A r) (G:Geom m→+K₂) :
    bare0 o π' ιc J R P L a G 0 =
      ((pointTrace m r - 2:ℤ):K₂)*G (oldTrace π' o R (read ιc J m)):=by
  rw [tame_mass,Hilbert.old_eigen o S₀ ho hχ hm hl hp hs ιc hb hc,
    map_zsmul,zsmul_eq_mul]

theorem tame_ground_pair (o:Oriented A f) (S₀:DyadicAt p π') (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param J m hN b₀ V c) (hs:Hilbert.ClearAt J N p)
    (ιc:AA→+*ℂ) (hb:Allow N b₀) (hc:r.Coprime N)
    (R:Reps A N r) (P:Split A r) (G:Geom m→+K₂) :
    centralProduct (bare0 o π' ιc J R P L a G) 0 =
      (((pointTrace m r - 2:ℤ):K₂)*G (oldTrace π' o R (read ιc J m)))^2:=by
  rw [centralProduct,inverse_trivial,tame_ground o S₀ ho hχ hm hl hp hs ιc hb hc,sq]

omit [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fact p.Prime] [NeZero N] in
theorem tame_disk (o:Oriented A f) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (J:Model)
    (R:Reps A N r) (P:Split A r) (G:Geom m→+K₂) (D:Fibre e o n) (θ:Test n) :
    bare o π ιc J R P L a z G D θ 0 =
      ∑d:Disk A n,θ (coord z d)*G
        (Hilbert.descending o π P ιc J m (D.orbit (R.rep d.1).val d.2)):=by
  unfold bare transform
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun d _=>?_)
  change (∑t:(ZMod r)ˣ, (θ (coord z d)*(0:Test h) (Angle.addr L a d.1 t)) *
      G (Angle.raised ιc J m 1 o π R P D (d,t)))=_
  rw [Hilbert.descending,map_sum,Finset.mul_sum]
  simp only [Angle.raised,Angle.deep,AddChar.zero_apply,mul_one,one_smul ℤ]
  exact Equiv.sum_comp unitsEquivNeZero
    (fun t:{x:ZMod r // x≠0}=>θ (coord z d)*G (read ιc J m (point π o
      (Hilbert.slice P (D.orbit (R.rep d.1).val d.2) (some t.val)))))

theorem tame_factor (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param J m hN b₀ V c) (hs:Hilbert.ClearAt J N p)
    (ιc:AA→+*ℂ) (hb:Allow N b₀) (hc:r.Coprime N) (hd:2∣N) (h₂:2<r)
    {D:Fibre S.e o n} {B:ℤ_[2]} (T:Ray.Siblings D R z P B) (θ:Test n) (G:Geom m→+K₂) :
    bare o π ιc J R P L a z G D θ 0 =
      Ray.factor (pointTrace m r) (θ (red n B)) *
        Ray.observe G (Ray.sum θ (coord z) (read ιc J m ∘ D.genuine π R)):=by
  have et:=congrArg (Ray.observe G) (T.euler (read ιc J m ∘ D.genuine π R) θ)
  rw [map_smul,smul_eq_mul] at et
  rw [tame_disk,←et]
  simp only [Ray.observe,Ray.sum,map_sum,LinearMap.liftBaseChange_tmul,smul_eq_mul]
  refine Finset.sum_congr rfl (fun d _=>?_)
  rw [Hilbert.disk_eigen ho hd hχ hm hl hp hs ιc hb hc h₂ T d (R.hq _)]
  rfl

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! The unscaled edge of this exact finite sheet over
the augmented tame character is the original pair times the full
squared Euler factor, even if that factor vanishes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire IsUltrametricDist
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
open Return Return.Landing QSeries Velu UpperHalfPlane ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative NumberField ReciprocalSums.EllipticCurves.Good
open scoped nonZeroDivisors
variable {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {p N n r h q:ℕ} [NeZero N] [Fact p.Prime] [Fact r.Prime] {f:Form p N}
    {π π':(𝓞 W)→+*ZMod N} {o:Oriented (𝓞 W) f} {S:DyadicAt p π} {χ:Quad ℚ}
    {m:ℚ} {J:Model} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {b₀:ℕ→ℤ} {hN:1<N}
    {R:Reps (𝓞 W) N r} {P:Split (𝓞 W) r} {z:ClassGroup (𝓞 W)→ℤ_[2]}
    {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup (𝓞 W)→M h}
    {B:ℤ_[2]} {G:Geom m→+K₂} {ιc:AA→+*ℂ}

theorem tame_pair (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param J m hN b₀ V c) (hs:Hilbert.ClearAt J N p)
    (ιc:AA→+*ℂ) (hb:Allow N b₀) (hc:r.Coprime N) (hd:2∣N) (h₂:2<r)
    {D:Fibre S.e o n} (T:Ray.Siblings D R z P B) (G:Geom m→+K₂)
    {θ:Test n} {ζ:AddChar (Tate.R n) K₂} (hn:0<n) (hθ:θ.IsPrimitive) (hζ:ζ.IsPrimitive) :
    bare o π ιc J R P L a z G D θ 0 * bare o π ιc J R P L a z G D θ⁻¹ 0 =
      (2:K₂)^(n+2) * (Ray.factor (pointTrace m r) (θ (red n B))^2 *
        Ray.paired θ ζ z G (read ιc J m ∘ D.genuine π R)):=by
  have hf:Ray.factor (pointTrace m r) (θ⁻¹ (red n B)) =
      Ray.factor (pointTrace m r) (θ (red n B)):=by
    rw [AddChar.inv_apply']
    unfold Ray.factor
    rw [inv_inv,sub_right_comm]
  rw [tame_factor ho hχ hm hl hp hs ιc hb hc hd h₂ T θ,
      tame_factor ho hχ hm hl hp hs ιc hb hc hd h₂ T θ⁻¹,hf,Ray.paired,
      ←Ray.gauss_read hn hθ hζ,←Ray.gauss_read hn (Ray.backwards hθ) hζ,
      ←Tate.gauss_pair hn hθ hζ]
  ring

theorem tame_shell (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param J m hN b₀ V c) (hs:Hilbert.ClearAt J N p)
    (ιc:AA→+*ℂ) (hb:Allow N b₀) (hc:r.Coprime N) (hd:2∣N) (h₂:2<r)
    {D:Fibre S.e o n} (T:Ray.Siblings D R z P B) (G:Geom m→+K₂)
    {θ:Test n} {ζ:AddChar (Tate.R n) K₂} (hn:0<n) (hθ:θ.IsPrimitive) (hζ:ζ.IsPrimitive)
    (C:Joint q h→ℤ_[2]) (hnq:n≤q)
    (hy:(2:K₂)^(n+2)*shell hnq θ 0 (incl ∘ C) =
      bare o π ιc J R P L a z G D θ 0 * bare o π ιc J R P L a z G D θ⁻¹ 0) :
    shell hnq θ 0 (incl ∘ C) = Ray.factor (pointTrace m r) (θ (red n B))^2 *
      Ray.paired θ ζ z G (read ιc J m ∘ D.genuine π R):=by
  apply mul_left_cancel₀ (pow_ne_zero (n+2) (by norm_num : (2:K₂)≠0))
  exact hy.trans (tame_pair ho hχ hm hl hp hs ιc hb hc hd h₂ T G hn hθ hζ)

theorem finite_augment {s:ℕ} (S₀:DyadicAt p π') (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param J m hN b₀ V c) (hs:Hilbert.ClearAt J N p)
    (ιc:AA→+*ℂ) (hb:Allow N b₀) (hc:r.Coprime N) (hd:2∣N) (h₂:2<r)
    (D:∀n,Fibre S.e o n) (G:Geom m→+K₂)
    (hf:FiniteSheet s q h (centralProduct (bare0 o π' ιc J R P L a G))
      (mixedProduct (fun n=>bare o π ιc J R P L a z G (D n)))) :
    ∃C:Joint q h→ℤ_[2],
      (∀η,centre η (incl ∘ C)=centralProduct (bare0 o π' ιc J R P L a G) η) ∧
      (centre 0 (incl ∘ C)=
        (((pointTrace m r - 2:ℤ):K₂)*G (oldTrace π' o R (read ιc J m)))^2) ∧
      (∀n,s≤n→∀hu:n≤q,∀(θ:Test n)(η:Test h),θ.IsPrimitive→
        (2:K₂)^(n+2)*shell hu θ η (incl ∘ C)=
          bare o π ιc J R P L a z G (D n) θ η * bare o π ιc J R P L a z G (D n) θ⁻¹ η⁻¹) ∧
      ∀n,s≤n→∀hu:n≤q,∀{B:ℤ_[2]},Ray.Siblings (D n) R z P B →
        ∀{θ:Test n}{ζ:AddChar (Tate.R n) K₂},0<n→θ.IsPrimitive→ζ.IsPrimitive→
        shell hu θ 0 (incl ∘ C) = Ray.factor (pointTrace m r) (θ (red n B))^2 *
          Ray.paired θ ζ z G (read ιc J m ∘ (D n).genuine π R):=by
  obtain ⟨C,hz,hy⟩:=hf
  refine ⟨C,hz,(hz 0).trans (tame_ground_pair o S₀ ho hχ hm hl hp hs ιc hb hc R P G),hy,?_⟩
  intro n hn hu B T θ ζ hn' hθ hζ
  apply tame_shell (L:=L) (a:=a) ho hχ hm hl hp hs ιc hb hc hd h₂ T G hn' hθ hζ C hu
  have e:=hy n hn hu θ 0 hθ
  rw [mixedProduct,inverse_trivial] at e
  exact e

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
