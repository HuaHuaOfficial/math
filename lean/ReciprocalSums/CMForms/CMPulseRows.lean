import ReciprocalSums.CMForms.CMPulseAugment

/-! Choose the auxiliary prime only after a finite
interval of genuine old levels is fixed. The same lower bound works
for every allowed Frobenius lift and every split orientation. -/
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

variable {q:ℕ} {R₀:Reps A N q}

omit [Fact r.Prime] [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fact p.Prime] [NeZero N] in
theorem duplicate (D:Fibre e o n) (hr:R.rep=R₀.rep) :
    D.genuine π R = D.genuine π R₀:=by
  funext i
  unfold Fibre.genuine
  rw [hr]

theorem transfer_rows {D:Fibre S.e o n} {B:ℤ_[2]} (hr:R.rep=R₀.rep)
    (T:Ray.Siblings D R₀ z P B) : Nonempty (Ray.Siblings D R z P B):=by
  refine ⟨⟨T.t,T.plus,T.minus,?_,?_,T.fwd,T.bwd,T.pin⟩⟩
  · intro i
    unfold Fibre.genuine
    rw [hr]
    exact T.left i
  · intro i
    unfold Fibre.genuine
    rw [hr]
    exact T.right i

theorem old_rows (S:DyadicAt p π) (R₀:Reps A N q) (ho:p%8=7) (hd:2∣N)
    (hf:Fans π) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hod:Odd (Fintype.card (ClassGroup A)))
    (ιc:AA→+*ℂ) (ha:Labels (e:=S.e) (o:=o) R₀ z)
    (hb:∀w,Ray.Law ιc o S.e π R₀ z w (b w).toAdd) (hχ:Cuts (-(p:ℚ)) χ)
    (D:∀n,Fibre S.e o n) (top:ℕ) :
    ∃K:ℕ,∀r:ℕ,∀[Fact r.Prime],K<r→∀g:cutGroup χ,AbsoluteFrob r g.val→
      2<r ∧ r.Coprime N ∧ Nonempty (Split A r) ∧
      ∀(P:Split A r) (R:Reps A N r),R.rep=R₀.rep→∀n:ℕ,0<n→n≤top→
        Nonempty (Ray.Siblings (D n) R z P (b g).toAdd):=by
  choose C w using fun n:ℕ=>Ray.rows (χ:=χ) (D (n+1)) R₀ ho hd hf hu hod ιc ha
  refine ⟨((∑n∈Finset.range top,C n)+N+p+2),?_⟩
  intro r hr h g hg
  have h₂:2<r:=by omega
  refine ⟨h₂,hr.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) (by omega)),
    Ray.split_at o hχ g hg h₂ (by omega),?_⟩
  intro P R hR n hn hnt
  cases n with
  | zero => omega
  | succ n =>
    have hC:C n≤∑j∈Finset.range top,C j:=Finset.single_le_sum
      (f:=C) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    obtain ⟨_,hw⟩:=w n
    obtain ⟨_,_,_,⟨T⟩⟩:=hw r (by omega) g _ P hg (hb g)
    exact transfer_rows hR T

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! The untwisted edge of one and the same sheet. The
Frobenius displacement comes from the law on the original representatives,
not a freshly chosen ratio attached to the augmented family. -/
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

variable {d:ℕ} {R₀:Reps (𝓞 W) N d} {b:cutGroup χ→*Multiplicative ℤ_[2]}

omit [Algebra.IsQuadraticExtension ℤ (𝓞 W)] [NeZero N] [Fact p.Prime] [Fact r.Prime] in
theorem duplicate_trace (hr:R.rep=R₀.rep) (π':(𝓞 W)→+*ZMod N) (o:Oriented (𝓞 W) f)
    (ιc:AA→+*ℂ) (J:Model) (m:ℚ) :
    oldTrace π' o R (read ιc J m)=oldTrace π' o R₀ (read ιc J m):=by
  unfold oldTrace base
  rw [hr]

theorem common_augment (S:DyadicAt p π) (S₀:DyadicAt p π')
    (R₀:Reps (𝓞 W) N d) (ho:p%8=7) (hd:2∣N)
    (hf:Fans π) (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1) (hod:Odd (Fintype.card (ClassGroup (𝓞 W))))
    (ιc:AA→+*ℂ) (ha:Labels (e:=S.e) (o:=o) R₀ z)
    (hb:∀w,Ray.Law ιc o S.e π R₀ z w (b w).toAdd) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param J m hN b₀ V c) (hs:Hilbert.ClearAt J N p)
    (hA:Allow N b₀) (D:∀n,Fibre S.e o n) (G:Geom m→+K₂)
    (s q:ℕ) (hs':0<s) :
    ∃K:ℕ,∀r:ℕ,∀ [Fact r.Prime],K<r→∀g:cutGroup χ,AbsoluteFrob r g.val→
      2<r ∧ r.Coprime N ∧ Nonempty (Split (𝓞 W) r) ∧
      ∀(P:Split (𝓞 W) r) (R:Reps (𝓞 W) N r),R.rep=R₀.rep→
      ∀{h:ℕ} (L:(ZMod r)ˣ→*Multiplicative (M h)) (a:ClassGroup (𝓞 W)→M h),
      FiniteSheet s q h (centralProduct (bare0 o π' ιc J R P L a G))
        (mixedProduct (fun n=>bare o π ιc J R P L a z G (D n))) →
      ∃C:Joint q h→ℤ_[2],
        (∀η,centre η (incl ∘ C)=centralProduct (bare0 o π' ιc J R P L a G) η) ∧
        (centre 0 (incl ∘ C)=
          (((pointTrace m r - 2:ℤ):K₂)*G (oldTrace π' o R₀ (read ιc J m)))^2) ∧
        (∀n,s≤n→∀hn:n≤q,∀(θ:Test n)(η:Test h),θ.IsPrimitive→
          (2:K₂)^(n+2)*shell hn θ η (incl ∘ C)=
            bare o π ιc J R P L a z G (D n) θ η * bare o π ιc J R P L a z G (D n) θ⁻¹ η⁻¹) ∧
        ∀n,s≤n→∀hn:n≤q,∀{θ:Test n}{ζ:AddChar (Tate.R n) K₂},θ.IsPrimitive→ζ.IsPrimitive→
          shell hn θ 0 (incl ∘ C) = Ray.factor (pointTrace m r) (θ (red n (b g).toAdd))^2 *
            Ray.paired θ ζ z G (read ιc J m ∘ (D n).genuine π R₀):=by
  obtain ⟨K,hK⟩:=old_rows S R₀ ho hd hf hu hod ιc ha hb hχ D q
  refine ⟨K,?_⟩
  intro r _ hr g hg
  obtain ⟨h₂,hc,hP,hT⟩:=hK r hr g hg
  refine ⟨h₂,hc,hP,?_⟩
  intro P R hR h L a he
  obtain ⟨C,hz,h₀,ht,hv⟩:=finite_augment S₀ ho hχ hm hl hp hs ιc hA hc hd h₂ D G he
  rw [duplicate_trace hR] at h₀
  refine ⟨C,hz,h₀,ht,?_⟩
  intro n hn hu θ ζ hθ hζ
  have hn':0<n:=lt_of_lt_of_le hs' hn
  obtain ⟨T⟩:=hT P R hR n hn' hu
  have e:=hv n hn hu T hn' hθ hζ
  rw [duplicate (D n) hR] at e
  exact e

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
