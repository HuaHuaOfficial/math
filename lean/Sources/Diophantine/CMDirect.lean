import DotsCMValues

/-! CP361--363. A zero bad-prime row has an actual odd CM point
function. Read the original (not a divided difference) coordinates,
in the same dual basis as the Jacobi table. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Return QSeries Return.Landing
open AstraSelmer G5.AstraFrob DotsCurve.Good DotsCurve.TateImage WeierstrassCurve
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
local notation "K₂" => ℂ_[2]

variable {p N n q : ℕ} {m : ℚ} {V : ℂ →+ Points (m:ℂ)} {c : ℂ}
    {M : Model} {z : ℍ} {t : ℂ} {ιc : AA →+* ℂ}

theorem disk_minus (m : ℚ) (hd : 2∣N) (ht:‖t‖<1) :
    eichlerDisk m N 0 (-t) = -eichlerDisk m N 0 t := by
  have h := disk_twist m (show Allow N 0 from by intro r _ _;simp) hd ht
  rw [show trim 0 [2]=0 from by ext i; simp [trim]] at h
  linear_combination -h

theorem ratio_coord {u : K₂} {v : Fin 3 → K₂} (hs:(leg u).Nonsingular v) (hz:v 2≠0) :
    Tube.ratio (toPoint (v:=u) v) = -v 0 / v 1 := by
  unfold toPoint
  rw [Projective.Point.toAffine_of_Z_ne_zero hs hz]
  change -(v 0/v 2) / (v 1/v 2)=_
  rw [←neg_div,div_div_div_cancel_right₀ hz]

/-- No non-vanishing assertion for the Y-coordinate or accidental
choice of a square root: these are precisely the group-valued
total-function coordinates that Tube.tag reads. -/
theorem tagged {P : PairClass} {hN:1<N} (hm : m≠0) (hl : m≠1)
    (h:Param M m hN 0 V c) (ha:AlgebraicAt ιc P)
    (hj:dualJ P=bothJ hN z) (hs:Landing.chart M N z 2≠0)
    (σ : ℂ →+* K₂) (δ : K₂) :
    Tube.tag (σ.comp ιc) δ (read ιc M m P) =
      (-σ (Landing.chart M N z 0)/σ (Landing.chart M N z 1))/δ := by
  have hx := (read_at hm hl h ha hj hs).1
  have he : σ.comp ιc ∘ coords M (liftJ ιc P) = σ ∘ Landing.chart M N z := by
    rw [chart_val M hN z,show ⇑(σ.comp ιc)=σ ∘ ιc from rfl,Function.comp_assoc,
      coords_map, show ιc ∘ liftJ ιc P=dualJ P from ha,hj]
  obtain ⟨h₁,h₂⟩ := project_map (σ.comp ιc)
    (show σ.comp ιc (ι ℚ m)=(m:K₂) from map_ratCast (σ.comp ιc) m) hx
  rw [he] at h₁ h₂
  have hz : (σ ∘ Landing.chart M N z) 2 ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hs
  change Tube.ratio (onPoints (σ.comp ιc) (show σ.comp ιc (ι ℚ m)=(m:K₂) from map_ratCast (σ.comp ιc) m)
    (toPoint (v:=ι ℚ m) (coords M (liftJ ιc P))))/δ=_
  rw [←h₂,ratio_coord h₁ hz]
  rfl

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A] [Fintype (ClassGroup A)]
    {f : Form p N} {o:Oriented A f} {π : A →+* ZMod N} {S : DyadicAt p π}
    {D:Fibre S.e o (n+1)} {R:Reps A N q} {j:Disk A (n+1)} {y v:A}
    [NeZero N] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem Fits.tag {hN:1<N} (hm : m≠0) (hl : m≠1)
    (h:Param M m hN 0 V c) (safe:Safe D N M)
    (hd:2∣N) (ho:p%8=7)
    (hf:Fits D (R.rep j.1).val j.2 y v)
    (hz:o.i y=o.i (2*v)*(z:ℂ)) (ιc : AA →+* ℂ) (σ : ℂ →+* K₂) (δ : K₂) :
    Tube.tag (σ.comp ιc) δ (read ιc M m (D.genuine π R j)) =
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
  exact tagged hm hl h hg hj (safe (hi.smaller hd) ht) σ δ

theorem exact_odd {hN:1<N} (hm : m≠0) (hl : m≠1)
    (h:Param M m hN 0 V c) (safe:Safe D N M)
    (hd:2∣N) (ho:p%8=7) (hfans:Fans π) (ιc : AA →+* ℂ)
    (R:Reps A N q) (j:Disk A (n+1)) :
    read ιc M m (D.genuine π R (Jet.twin n j)) = -read ιc M m (D.genuine π R j) := by
  obtain ⟨y,v,hf⟩ := fits D (J:=R.rep j.1) ho hd (R.hN _) hfans j.2
  let z : ℍ := ⟨_,upper hf.pos⟩
  have hZ : o.i y=o.i (2*v)*(z:ℂ) := (mul_div_cancel₀ _ (det_ne hf.pos)).symm
  obtain ⟨ha,hb⟩ := values hm hl h safe hd hfans (all_genuine S ho hd D R ιc)
      hf hZ (s:=[]) (by simp [From]) (by simp) (Align.empty j)
  rw [List.prod_nil,pow_one,disk_minus m hd (qt_small z.im_pos),mul_neg,map_neg] at hb
  rw [List.prod_nil,pow_one] at ha
  have hi : Function.Injective (plain ιc m) :=
    onPoints_injective ιc (show ιc (ι ℚ m)=(m:ℂ) from map_ratCast ιc m)
  apply hi
  rw [map_neg,hb,ha]

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.disk_minus
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.ratio_coord
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Fits.tag
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.exact_odd
end