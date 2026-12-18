import ReceiverSplitSlices
import DotsCMConductor

/-! Remove the chart-basepoint exception uniformly at conductor 1 and at
all later split/dyadic conductors. The threshold depends only on M,N. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Hilbert
open Tate PeriodPair Velu UpperHalfPlane Filter Return Return.Landing
open scoped Classical MatrixGroups

variable {p N:ℕ} {f:Form p N} {A:Type} [CommRing A] {o:Oriented A f}
    {H:AddSubgroup A} {z:ℍ}

def locus (z:ℍ) : Set ℕ :=
  {p | p.Prime ∧ ∃a:ℚ, Real.sqrt (p:ℝ) = (a:ℝ) * (z:ℂ).im}

theorem in_locus (hp:p.Prime) (hw:Wide H) (hz:Shape o H z) :
    p ∈ locus z := by
  obtain ⟨k,hk,h⟩ := hw
  have ht : Stabilizes o z k :=
    (hz.stabilizes k).mpr fun x t _=>by rw [mul_assoc];exact h _
  obtain ⟨i,j,hi⟩ := ht o.root 0 1
  have hi' := congrArg Complex.im hi
  have hm : o.i o.root*2=(Real.sqrt p:ℂ)*Complex.I-f.b := by
    rw [o.at_root,Form.w,div_mul_cancel₀ _ (by norm_num : (2:ℂ)≠0)]
  have hum : (o.i o.root).im * 2 = Real.sqrt p := by simpa using congrArg Complex.im hm
  simp at hi'
  refine ⟨hp,(2:ℚ)*i/k,?_⟩
  have hn : (k:ℝ)≠0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast
  field_simp
  rw [←hum]
  change (o.i o.root).im * 2 * k=2 * i * z.im
  linear_combination 2*hi'

theorem locus_small (z:ℍ) : (locus z).Finite := by
  apply Set.Subsingleton.finite
  rintro p ⟨hp,a,ha⟩ q ⟨hq,b,hb⟩
  have hbn : (b:ℝ)≠0 := by
    intro hn
    rw [hn,zero_mul] at hb
    exact (Real.sqrt_pos.mpr (by exact_mod_cast hq.pos)).ne' hb
  have hs : (↑(p*q):ℚ)=((a/b)*(q:ℚ))^2 := by
    apply Rat.cast_injective (α:=ℝ)
    have he : Real.sqrt p = ((a:ℝ)/b)*Real.sqrt q := by
      rw [ha,hb,←mul_assoc,div_mul_cancel₀ _ hbn]
    have he' := congrArg (fun t:ℝ=>t^2) he
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)] at he'
    push_cast
    rw [he']
    ring
  have hsq : IsSquare (↑(p*q):ℚ) := (isSquare_iff_exists_sq _).mpr ⟨_,hs⟩
  rw [Rat.isSquare_natCast_iff] at hsq
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hsq
  by_contra he
  have ht := congrArg (fun n : ℕ => n.factorization p) hr
  rw [Nat.factorization_mul hp.ne_zero hq.ne_zero,Finsupp.add_apply,hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd ((Nat.prime_dvd_prime_iff_eq hp hq).not.mpr he),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ht
  omega

def ClearAt (M:Model) (N p:ℕ) : Prop :=
  ∀ {A:Type} [CommRing A] {f:Form p N} {o:Oriented A f}
    {H:AddSubgroup A} {z:ℍ}, Wide H → Shape o H z → Landing.chart M N z 2≠0

theorem clean_at_all (M:Model) (hN:1<N)
    (he:∀ᶠ z:ℍ in atImInfty, Landing.chart M N z 2≠0) :
    ∃B:ℕ,∀p>B,p.Prime→ClearAt M N p := by
  obtain ⟨Z,hZ⟩ := chart_finite M hN he
  have hfin : (⋃z∈(Z:Set ℍ),locus z).Finite :=
    Z.finite_toSet.biUnion (fun z _=>locus_small z)
  obtain ⟨B,hB⟩ := hfin.bddAbove
  refine ⟨B,?_⟩
  intro p hb hp A _ f o H z hw hz h₀
  obtain ⟨γ,hγ⟩ := hZ z h₀
  apply (not_le_of_gt hb) (hB ?_)
  exact Set.mem_iUnion.mpr ⟨γ•z,Set.mem_iUnion.mpr ⟨hγ,in_locus hp hw (hz.translate γ)⟩⟩

variable {π:A→+*ZMod N} [NeZero N] [Fact p.Prime]

-- The basis construction of CP329 (DotsCMAssembly.initial_axes is private).
omit [NeZero N] [Fact p.Prime] in
private theorem axes {L M : PeriodPair} {H : AddSubgroup A}
    (hN : 1<N) (hc : covered π H)
    (hL : ∀z:ℂ,z∈L.lattice ↔ z∈(level π H).map o.i.toAddMonoidHom)
    (hM : ∀z:ℂ,z∈M.lattice ↔ z∈H.map o.i.toAddMonoidHom) :
    ∃ y w:A, IsUnit (π y) ∧ 0<det (o.i y) (o.i w) ∧
      Runs H y w ∧ Runs (level π H) ((N:A)*y) w := by
  obtain ⟨C,_⟩ := of_level o π H hc hL hM
  obtain ⟨D,_,_,_,hC⟩ := oriented_cover C hN
  have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have h₁ : D.w/(N:ℂ) ∈ M.lattice := (hC _).mpr ⟨0,1,by simp ; ring⟩
  have h₂ : -(D.w*(D.z:ℂ)) ∈ L.lattice := (D.mem _).mpr ⟨-1,0,by simp⟩
  obtain ⟨y,hy,hy'⟩ := (hM _).mp h₁
  obtain ⟨w,hw,hw'⟩ := (hL _).mp h₂
  change o.i y = D.w/(N:ℂ) at hy'
  change o.i w = -(D.w*(D.z:ℂ)) at hw'
  have hH : Runs H y w := by
    refine Runs.mk hy hw.1 ?_
    intro x hx
    obtain ⟨i,j,hij⟩ := (hC (o.i x)).mp ((hM _).mpr ⟨x,hx,rfl⟩)
    refine ⟨j,-i,o.inj ?_⟩
    rw [map_add,map_mul,map_mul,map_intCast,map_intCast,hy',hw',hij]
    push_cast
    field_simp ; ring
  have hT : Runs (level π H) ((N:A)*y) w := by
    have ht : (N:A)*y ∈ level π H := by
      rw [←nsmul_eq_mul]
      exact ⟨H.nsmul_mem hy _,show π (N • y)=0 by simp [nsmul_eq_mul]⟩
    refine Runs.mk ht hw ?_
    intro x hx
    obtain ⟨i,j,hij⟩ := (D.mem (o.i x)).mp ((hL _).mpr ⟨x,hx,rfl⟩)
    refine ⟨j,-i,o.inj ?_⟩
    simp only [map_add,map_mul,map_intCast,map_natCast,map_neg,hy',hw',hij,Int.cast_neg]
    field_simp ; ring
  refine ⟨y,w,first_unit hc hH hw.2,?_,hH,hT⟩
  rw [hy',hw',show det (D.w/(N:ℂ)) (-(D.w*(D.z:ℂ))) =
      Complex.normSq D.w*(D.z:ℂ).im/(N:ℝ) by
    simp only [det,Complex.normSq_apply,Complex.div_natCast_re,Complex.div_natCast_im,
      Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im]
    ring]
  exact div_pos (mul_pos (Complex.normSq_pos.mpr D.nw) D.z.im_pos) (by positivity)

theorem Wide.basis (o:Oriented A f) (hN:1<N) (hc:covered π H) (hw:Wide H) :
    ∃y w:A, ∃z:ℍ, IsUnit (π y) ∧ π w=0 ∧ Runs H y w ∧
      o.i w≠0 ∧ o.i y=o.i w*(z:ℂ) := by
  have period (G:AddSubgroup A) (hg:Wide G) :
      ∃M:PeriodPair,∀t:ℂ,t∈M.lattice ↔ t∈G.map o.i.toAddMonoidHom := by
    obtain ⟨k,hk,h⟩ := hg
    exact Lambda.period o (n:=(k:ℤ)) (by exact_mod_cast hk)
      (by simpa only [Int.cast_natCast,mul_one] using h 1)
      (by simpa only [Int.cast_natCast] using h o.root)
  obtain ⟨M,hM⟩ := period H hw
  obtain ⟨k,hk,h⟩ := hw
  have hlevel : Wide (level π H) := by
    refine ⟨k*N,Nat.mul_pos hk (NeZero.pos _),fun x=>?_⟩
    rw [Nat.cast_mul,mul_assoc]
    exact ⟨h _,by simp⟩
  obtain ⟨L,hL⟩ := period _ hlevel
  obtain ⟨y,w,hy,hd,hH,hK⟩ := axes (o:=o) hN hc hL hM
  refine ⟨y,w,⟨o.i y/o.i w,upper hd⟩,hy,hK.second.2,hH,det_ne hd,?_⟩
  change o.i y=o.i w*(o.i y/o.i w)
  field_simp [det_ne hd]

variable {y w:A}

omit [NeZero N] [Fact p.Prime] in
theorem shaped_pair (hN:1<N) (h:Runs H y w) (hy:IsUnit (π y)) (hw:π w=0)
    (hw':o.i w≠0) (hz:o.i y=o.i w*(z:ℂ)) :
    Shape o H z ∧ dualJ (point π o H)=bothJ hN z := by
  have hs := h.shape hw' hz
  have hs' : Shape o (level π H) (otherZ hN z) := by
    apply (h.at_level hy hw).shape hw'
    change o.i ((N:A)*y)=o.i w*((N:ℂ)*z)
    rw [map_mul,map_natCast,hz];ring
  refine ⟨hs,?_⟩
  change ![(cusp (H.map o.i.toAddMonoidHom))⁻¹,
    (cusp ((level π H).map o.i.toAddMonoidHom))⁻¹]=_
  rw [hs.j,hs'.j]
  rfl

variable {r:ℕ} [Fact r.Prime]

omit [NeZero N] [Fact p.Prime] in
theorem shaped_part (hN:1<N) (hr:r.Coprime N) (hy:IsUnit (π y)) (hw:π w=0)
    (hw':o.i w≠0) (hz:o.i y=o.i w*(z:ℂ)) (i:Option (Fin r))
    (h:Runs H (part y w i) (last w i)) :
    Shape o H (newZ r z i) ∧ dualJ (point π o H)=bothJ hN (newZ r z i) := by
  have hc : (r:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:r.Prime).ne_zero
  cases i with
  | none =>
    have hu : IsUnit (π ((r:A)*y)) := by
      rw [map_mul,map_natCast]
      exact ((ZMod.isUnit_iff_coprime r N).mpr hr).mul hy
    apply shaped_pair hN h hu hw hw'
    change o.i ((r:A)*y)=o.i w*((r:ℂ)*z)
    rw [map_mul,map_natCast,hz];ring
  | some i =>
    have h₁ : IsUnit (π (y+(i.val:A)*w)) := by rw [map_add,map_mul,hw,mul_zero,add_zero];exact hy
    have h₂ : π ((r:A)*w)=0 := by rw [map_mul,hw,mul_zero]
    have hn : o.i ((r:A)*w)≠0 := by rw [map_mul,map_natCast];exact mul_ne_zero hc hw'
    apply shaped_pair hN h h₁ h₂ hn
    change o.i (y+(i.val:A)*w)=o.i ((r:A)*w)*(((z:ℂ)+(i.val:ℂ))/r)
    rw [map_add,map_mul,map_mul,map_natCast,map_natCast,hz]
    field_simp

#print axioms Wide.basis
#print axioms shaped_part
#print axioms in_locus
#print axioms locus_small
#print axioms clean_at_all
end DotsCurve.Center.Receiver.CM.AxisPair.Hilbert
