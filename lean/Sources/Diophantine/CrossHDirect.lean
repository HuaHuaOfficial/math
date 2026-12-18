import DotsCrossHTag
import DotsCrossHValues
import DotsCrossKClear
import DotsCrossPHecke

/-! Recovering the actual dyadic tag and the odd involution on
the unmodified CM table in the three-root model. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center.Receiver
open CM CM.AxisPair CM.Tate CM.Velu CM.Dyadic CM.Return
open CM.QSeries (Allow trim qt qt_small)
open CM.Return.Landing (Model coords coords_map bothJ chart_val)
open WeierstrassCurve UpperHalfPlane
open G5.AstraFrob (AA)
open AstraSelmer (ι)
open scoped Classical nonZeroDivisors
local notation "K₂" => ℂ_[2]
variable {p N n q : ℕ} {α β:ℚ} {c:ℂ} {M:Model} {z:ℍ} {t:ℂ} {ιc:AA→+*ℂ}

namespace Series
theorem disk_minus (m : WeierstrassCurve ℚ) (hd : 2∣N) (ht:‖t‖<1) :
    eichlerDisk m N 0 (-t) = -eichlerDisk m N 0 t := by
  have h := disk_twist m (show Allow N 0 from by intro r _ _;simp) hd ht
  rw [show trim 0 [2]=0 from by ext i; simp [trim]] at h
  linear_combination -h
end Series

theorem ratio_coord {a b:K₂} {v:Fin 3 → K₂} (hs:(leg a b).Nonsingular v) (hz:v 2≠0) :
    actualRatio (toPoint (u:=a) (v:=b) v) = -v 0 / v 1 := by
  unfold toPoint
  rw [Projective.Point.toAffine_of_Z_ne_zero hs hz]
  change -(v 0/v 2) / (v 1/v 2)=_
  rw [←neg_div,div_div_div_cancel_right₀ hz]

namespace ComplexFrame
variable (F:ComplexFrame α β)

theorem tagged {P:PairClass} {hN:1<N} (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (h:F.Param M hN 0 c) (ha:AlgebraicAt ιc P)
    (hj:dualJ P=bothJ hN z) (hs:Landing.chart M N z 2≠0)
    (σ : ℂ →+* K₂) (δ : K₂) :
    Triad.tag (σ.comp ιc) δ (Triad.read ιc M α β P) =
      (-σ (Landing.chart M N z 0)/σ (Landing.chart M N z 1))/δ := by
  have hx := (F.read_at hα hβ hab h ha hj hs).1
  have he : σ.comp ιc ∘ coords M (liftJ ιc P) = σ ∘ Landing.chart M N z := by
    rw [chart_val M hN z,show ⇑(σ.comp ιc)=σ ∘ ιc from rfl,Function.comp_assoc,
      coords_map, show ιc ∘ liftJ ιc P=dualJ P from ha,hj]
  have hα' : σ.comp ιc (ι ℚ α)=(α:K₂) := map_ratCast (σ.comp ιc) α
  have hβ' : σ.comp ιc (ι ℚ β)=(β:K₂) := map_ratCast (σ.comp ιc) β
  obtain ⟨h₁,h₂⟩ := Triad.project_map (σ.comp ιc) hα' hβ' hx
  rw [he] at h₁ h₂
  have hz : (σ ∘ Landing.chart M N z) 2 ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hs
  change actualRatio (G5.CTSk.onPoints (σ.comp ιc) (model_map (σ.comp ιc) hα' hβ')
    (toPoint (u:=ι ℚ α) (v:=ι ℚ β) (coords M (liftJ ιc P))))/δ=_
  rw [←h₂,Triad.ratio_coord h₁ hz]
  rfl

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A] [Fintype (ClassGroup A)]
    {f : Form p N} {o:Oriented A f} {π : A →+* ZMod N} {S : DyadicAt p π}
    {D:Fibre S.e o (n+1)} {R:Reps A N q} {j:CM.Disk A (n+1)} {y v:A}
    [NeZero N] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem fits_tag {hN:1<N} (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (h:F.Param M hN 0 c) (safe:Safe D N M)
    (hd:2∣N) (ho:p%8=7)
    (hf:Fits D (R.rep j.1).val j.2 y v)
    (hz:o.i y=o.i (2*v)*(z:ℂ)) (ιc : AA →+* ℂ) (σ : ℂ →+* K₂) (δ : K₂) :
    Triad.tag (σ.comp ιc) δ (Triad.read ιc M α β (D.genuine π R j)) =
      (-σ (Landing.chart M N z 0)/σ (Landing.chart M N z 1))/δ := by
  have hg := all_genuine S ho hd D R ιc j
  have hi := R.hN j.1
  have hpoint : D.marked π (R.rep j.1).val j.2 = D.genuine π R j := D.clean_eq π hi j.2
  have he : level π (D.orbit (R.rep j.1).val j.2) =
      D.orbit ((R.rep j.1).val*RingHom.ker π) j.2 := by
    rw [hi.ker_inf];exact D.toSplit.same_line π _
  have hL := hf.L
  rw [he] at hL
  obtain ⟨ht,hj⟩ := twins hN hf.H hL (det_ne hf.pos) hz
  rw [hpoint] at hj
  exact F.tagged hα hβ hab h hg hj (safe (hi.smaller hd) ht) σ δ

theorem exact_odd {hN:1<N} (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (h:F.Param M hN 0 c) (safe:Safe D N M)
    (hd:2∣N) (ho:p%8=7) (hfans:Fans π) (ιc : AA →+* ℂ)
    (R:Reps A N q) (j:CM.Disk A (n+1)) :
    Triad.read ιc M α β (D.genuine π R (CM.QSeries.Jet.twin n j)) = -Triad.read ιc M α β (D.genuine π R j) := by
  obtain ⟨y,v,hf⟩ := fits D (J:=R.rep j.1) ho hd (R.hN _) hfans j.2
  let z : ℍ := ⟨_,upper hf.pos⟩
  have hZ : o.i y=o.i (2*v)*(z:ℂ) := (mul_div_cancel₀ _ (det_ne hf.pos)).symm
  obtain ⟨ha,hb⟩ := F.values hα hβ hab h safe hd hfans (all_genuine S ho hd D R ιc)
      hf hZ (s:=[]) (by simp [From]) (by simp) (Align.empty j)
  rw [List.prod_nil,pow_one,Series.disk_minus (E α β) hd (qt_small z.im_pos),mul_neg,map_neg] at hb
  rw [List.prod_nil,pow_one] at ha
  apply plain_injective ιc α β
  rw [map_neg,hb,ha]

end ComplexFrame
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Series.disk_minus
#print axioms DotsLift.CrossPrime.Triad.ratio_coord
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.tagged
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.fits_tag
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.exact_odd
