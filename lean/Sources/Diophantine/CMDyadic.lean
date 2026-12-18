import DotsCMDivisors

/-! CP359--360. The same oriented basis for all odd and dyadic tests.
The odd intermediate class is fixed before the dyadic descent. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Return QSeries
open AstraQuadraticOrder
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic

variable {A : Type} [CommRing A] {p N n d k q : ℕ} {f : Form p N}
    {o : Oriented A f} {π : A →+* ZMod N} {I : Ideal A} {u : U n}
    {y w : A} {z : ℍ}

theorem Runs.unit_level {B : AddSubgroup A} (hr: Runs B y w)
    (hy : IsUnit (π y)) (hw : π w=0) :
    Runs (level π B) ((N:A)*y) w := by
  have ht : (N:A)*y ∈ level π B := by
    rw [←nsmul_eq_mul]
    exact ⟨B.nsmul_mem hr.first _,show π (N • y)=0 by simp [nsmul_eq_mul]⟩
  refine Runs.mk ht ⟨hr.second,hw⟩ ?_
  rintro x ⟨hx,h₀⟩
  obtain ⟨i,j,rfl⟩ := (hr _).mp hx
  change π _=0 at h₀
  rw [map_add,map_mul,map_mul,map_intCast,hw,mul_zero,add_zero] at h₀
  have hi : (N:ℤ)∣i := (ZMod.intCast_zmod_eq_zero_iff_dvd i N).mp
    (hy.mul_left_inj.mp (by rw [h₀,zero_mul]))
  obtain ⟨r,rfl⟩ := hi
  exact ⟨r,j,by rw [Int.cast_mul,Int.cast_natCast];ring⟩

theorem Shape.cancel_scale {c : A} {B : AddSubgroup A}
    (hc : o.i c≠0) (hs : Shape o (scale c B) z) : Shape o B z := by
  obtain ⟨t,ht,h⟩ := hs
  refine ⟨t/o.i c,div_ne_zero ht hc,fun x => ?_⟩
  have hp : o.i c*x ∈ (scale c B).map o.i.toAddMonoidHom ↔
      x∈B.map o.i.toAddMonoidHom := by
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,he⟩
      refine ⟨v,hv,?_⟩
      change o.i (c*v)=o.i c*x at he
      rw [map_mul] at he
      exact mul_left_cancel₀ hc he
    · rintro ⟨v,hv,rfl⟩
      exact ⟨c*v,⟨v,hv,rfl⟩,map_mul o.i c v⟩
  rw [←hp,h]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  rw [div_mul_eq_mul_div,eq_div_iff hc,mul_comm x]

def stretch (z:ℍ) (k d:ℕ) (ho:Odd d) : ℍ :=
  ⟨(2:ℂ)^k*d*(z:ℂ),by
    rw [show (2:ℂ)^k*d=(((2:ℝ)^k*d:ℝ):ℂ) by simp,Complex.im_ofReal_mul]
    have hdp : 0 < d := by obtain ⟨i,hi⟩ := ho;omega
    exact mul_pos (by positivity) z.im_pos⟩

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] {S:DyadicAt p π}

theorem Runs.descend (D:Fibre S.e o n) (hd:2∣N) (hi:Clean I 2)
    (hu:IsUnit (π y)) (hw:π w=0) (hp:o.i w≠0)
    (hz:o.i y=o.i w*(z:ℂ)) (hH:Runs (D.orbit I u) ((d:A)*y) w)
    (ho:Odd d) (hk:2^k∣N) (hkn:k≤n+2) :
    Shape o (descendant o S.e I u (n+2-k)) (stretch z k d ho) := by
  have hc : Nat.Coprime d (2^k) := (Nat.coprime_two_right.mpr ho).pow_right _
  have hy : IsUnit (Head.part π hk ((d:A)*y)) := by
    rw [map_mul,map_natCast]
    exact ((ZMod.isUnit_iff_coprime _ _).mpr hc).mul (hu.map (ZMod.castHom hk (ZMod (2^k))))
  have hw₀ : Head.part π hk w=0 := by
    change ZMod.castHom hk (ZMod (2^k)) (π w)=0
    rw [hw,map_zero]
  have h₁ := hH.unit_level hy hw₀
  have he : level (Head.part π hk) (D.orbit I u) =
      scale ((2:A)^k) (descendant o S.e I u (n+2-k)) := by
    have hker : RingHom.ker (Head.part π hk)=RingHom.ker ((red k).comp S.e) := by
      rw [Head.part,←S.level k hk,red,←S.place k]
    rw [←descendant_top o S.e I D u]
    change descendant o S.e I u (n+2) ⊓ (RingHom.ker (Head.part π hk)).toAddSubgroup = _
    rw [hker]
    have H := level_power o S.e hd hi (lift u).isUnit (n+2-k) k
    rw [Nat.sub_add_cancel hkn] at H
    exact H
  rw [he] at h₁
  apply Shape.cancel_scale (o:=o) (c:=(2:A)^k)
    (by rw [map_pow,map_ofNat];exact pow_ne_zero _ (by norm_num))
  refine h₁.shape hp ?_
  change _=o.i w*((2:ℂ)^k*d*(z:ℂ))
  rw [map_mul,map_mul,map_natCast,map_natCast,hz,Nat.cast_pow,Nat.cast_ofNat]
  ring

variable [NeZero N] [CharZero A] {v:A}

/-- The same J and same u serve all k. In particular the two chart
heads k and k+1 are adjacent on one true descending chain. -/
theorem Fits.down {D:Fibre S.e o (n+1)} {u:U (n+1)} (hf:Fits D I u y v)
    (hi:Clean I N) (hd:2∣N) (hfans:Fans π)
    (hz:o.i y=o.i (2*v)*(z:ℂ)) (ho:Odd d)
    (hdiv:d∣(tame N).toList.prod*N) :
    ∃ J:Ideal A, Clean J 2 ∧ ∀ k:ℕ, 2^k∣N → k≤n+3 →
      Shape o (descendant o S.e J u (n+3-k)) (stretch z k d ho) := by
  have ht : From N (tame N).toList := by intro r hr; simpa using hr
  obtain ⟨s,t,hs,hs',_,htd,hdt⟩ := ht.factor (Finset.nodup_toList _) hdiv
  have htodd : Odd t := ho.of_dvd_nat ⟨_,hdt⟩
  have hw : Clean (branch π s * I * RingHom.ker (Head.part π htd)) 2 :=
    (hs.clean (hi.smaller hd) π).mul_left (clean_odd htodd (Head.part π htd))
  have hpos : 0<det (o.i ((s.prod:A)*y)) (o.i (2*v)) := by
    rw [map_mul,map_natCast,←Complex.ofReal_natCast]
    have hsp : (0:ℝ)<s.prod :=
      Nat.cast_pos.mpr (by obtain ⟨k,hk⟩ := hs.odd; omega)
    have hp := hf.pos
    unfold det at hp ⊢
    rw [Complex.im_ofReal_mul,Complex.re_ofReal_mul,mul_assoc,mul_assoc,←mul_sub]
    exact mul_pos hsp hp
  obtain ⟨h₁,h₂⟩ := translate_both hi hf.all hf.H hf.L hf.unit hfans hs hs'
  have H := Runs.middle htd h₁ h₂ hpos
  rw [←mul_assoc,←Nat.cast_mul,←hdt] at H
  refine ⟨_,hw,fun k hk hl => ?_⟩
  exact Runs.descend D hd hw hf.unit (show π (2*v)=0 from by rw [map_mul,hf.ker,mul_zero])
    (det_ne hf.pos) hz H ho hk hl

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Runs.unit_level
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Shape.cancel_scale
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Runs.descend
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Fits.down
end