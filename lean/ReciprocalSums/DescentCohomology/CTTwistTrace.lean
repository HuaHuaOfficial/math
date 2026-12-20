import ReciprocalSums.DescentCohomology.CTFieldSum
import ReciprocalSums.CMForms.CMSeries
import ReciprocalSums.WeilPairing.GoodWall

/-!
# Trace comparison over the complete odd support off U,V
Conventional bad-place traces here are obtained by counting all affine
solutions on the reduced equation, not just the nonsingular locus.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open WeierstrassCurve ReciprocalSums.EllipticCurves.TateImage Finset ZMod CM.QSeries ReciprocalSums.WeilPairing.FixedOdd
open scoped Classical

variable {d X Y T U V q:ℕ} {m:ℚ} [hq:Fact q.Prime]

lemma frame_fraction (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) : m.num=T ∧ m.den=U*V := by
  have hp : 0<((U*V:ℕ):ℤ):=by exact_mod_cast Nat.mul_pos fr.up.pos fr.vp.pos
  have he : m=((T:ℤ):ℚ)/(((U*V:ℕ):ℤ):ℚ):=by
    rw [fr.mval,Int.cast_natCast,Int.cast_natCast]
  have hc : (T:ℤ).natAbs.Coprime (((U*V:ℕ):ℤ).natAbs):=by
    simpa only [Int.natAbs_natCast] using fr.cpt
  rw [he]
  exact ⟨Rat.num_div_eq_of_coprime hp hc,
    Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime hp hc)⟩

lemma residue_rewrite (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) (hp:¬q∣U*V) :
    ¬q∣m.den ∧ (B U V:ZMod q)≠0 ∧
      (A T U V:ZMod q)/(B U V:ZMod q)=muBar m q := by
  obtain ⟨ha,hb⟩:=frame_fraction fr
  refine ⟨by rwa [hb],?_⟩
  have hneq : ((U*V:ℕ):ZMod q)≠0:=mt (ZMod.natCast_eq_zero_iff _ _).mp hp
  rw [muBar,ha,hb,A,B]
  rcases (sign fr.zodd).1 with h|h <;> rw [h] <;>
    simp only [one_mul,neg_one_mul,Int.cast_natCast,Int.cast_neg,neg_div_neg_eq,
      neg_ne_zero] <;> exact ⟨hneq,True.intro⟩

lemma cast_zero (x:ℤ) : (x:ZMod q)=0 ↔ q∣x.natAbs := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

lemma nodes (ho:q≠2) (hm:¬q∣m.den) :
    (q∣bad m ↔ muBar m q=0 ∨ muBar m q=1) := by
  have he:¬q∣2:=mt (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp ho
  have hdn:(m.den:ZMod q)≠0:=mt (ZMod.natCast_eq_zero_iff _ _).mp hm
  simp only [bad,hq.out.dvd_mul,he,hm,false_or,muBar,←cast_zero,
    or_false,div_eq_iff hdn,one_mul,zero_mul,
    Int.cast_sub,Int.cast_natCast,sub_eq_zero]

lemma frame_bad (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) (ho:q≠2) (hp:¬q∣U*V) :
    (q:ℤ)∣(curve d X Y U V).Δ ↔ q∣bad m := by
  obtain ⟨hd,hb,hμ⟩:=residue_rewrite fr hp
  have ha:(A T U V:ZMod q)=(B U V:ZMod q)+16*(H d X Y U V:ZMod q):=by
    rw [(difference fr).1]
    push_cast;rfl
  have h₁ : ((A T U V:ZMod q)=(B U V:ZMod q)) ↔ (H d X Y U V:ZMod q)=0 := by
    rw [ha,add_eq_left,show (16:ZMod q)=2^4 by ring,mul_eq_zero]
    exact or_iff_right (pow_ne_zero 4 (two_nz ho))
  rw [nodes ho hd,←hμ,←ZMod.intCast_zmod_eq_zero_iff_dvd,(inv fr).2,
    Int.cast_pow,Int.cast_mul,Int.cast_mul,div_eq_zero_iff,div_eq_iff hb,one_mul,h₁]
  simp [mul_eq_zero,hb,pow_eq_zero_iff]

lemma sign_minus (ho:q≠2) :
    (Node.localSign (-1:ℚ_[q]):ℤ)=quadraticChar (ZMod q) (-1) := by
  have hc : ((-1:ℤ):ZMod q)≠0:=by simp
  have he:=ReciprocalSums.Diophantine.Parity.Sq.iff_jacobi (p:=q) (z:=-1) ho
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) q).mpr hc)
  rw [←jacobiSym.legendreSym.to_jacobiSym,ReciprocalSums.Diophantine.Parity.Sq,Rat.cast_intCast,
    Int.cast_neg,Int.cast_one] at he
  rw [show quadraticChar (ZMod q) (-1)=legendreSym q (-1) by simp [legendreSym]]
  rw [Node.localSign]
  split
  · rename_i h
    rw [he.mp h];rfl
  · rename_i h
    rw [(legendreSym.eq_neg_one_iff_not_one q hc).mpr (mt he.mpr h)]
    rfl

lemma nodes_at (ho:q≠2) (hd:¬q∣m.den) (hb:q∣bad m) :
    naked (muBar m q)=badTrace m q := by
  have hdn:(m.den:ZMod q)≠0:=mt (ZMod.natCast_eq_zero_iff _ _).mp hd
  have hv:‖(m.den:ℚ_[q])‖=1:=Padic.norm_natCast_eq_one_iff.mpr
    (hq.out.coprime_iff_not_dvd.mpr hd)
  have hm : (m:ℚ_[q])=(m.num:ℚ_[q])/(m.den:ℚ_[q]):=by
    conv_lhs => rw [←m.num_div_den]
    push_cast;rfl
  have hne:(m.den:ℚ_[q])≠0:=Nat.cast_ne_zero.mpr m.den_ne_zero
  have hμ : ‖(m:ℚ_[q])‖<1 ↔ muBar m q=0 := by
    rw [hm,norm_div,hv,div_one,Padic.norm_intCast_lt_one_iff,muBar,div_eq_zero_iff,
      or_iff_left hdn,ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases (nodes ho hd).mp hb with h|h
  · rw [badTrace,scaleAt,ite_eq_left (hμ.mpr h),Padic.valuation_one,
      ite_eq_left Even.zero,sign_minus ho,h,naked_zero ho]
  · have he:‖(m:ℚ_[q])-1‖<1:=by
      rw [hm,div_sub_one hne,norm_div,hv,div_one,
        ←Int.cast_natCast,←Int.cast_sub,Padic.norm_intCast_lt_one_iff,
        ←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,sub_eq_zero]
      exact ((div_eq_iff hdn).mp h).trans (one_mul _)
    have h₀:¬muBar m q=0:=by rw [h];exact one_ne_zero
    have hx:Padic.valuation (-1:ℚ_[q])=0:=by
      have hl:=Padic.valuation_mul (show (-1:ℚ_[q])≠0 by simp) (by simp : (-1:ℚ_[q])≠0)
      rw [neg_mul_neg,one_mul,Padic.valuation_one] at hl
      omega
    rw [badTrace,scaleAt,ite_eq_right (mt hμ.mp h₀),ite_eq_left he,hx,ite_eq_left Even.zero,
      neg_neg,h,naked_one ho,Node.localSign,ite_eq_left IsSquare.one]
    rfl

theorem raw_at (fr:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) (ho:q≠2) (hp:¬q∣U*V) :
    quadraticChar (ZMod q) (B U V:ZMod q) * raw (curve d X Y U V) q =
      if q∣bad m then badTrace m q else pointTrace m q := by
  obtain ⟨hd,hb,hμ⟩:=residue_rewrite fr hp
  rw [(difference fr).1] at hμ
  rw [curve,raw_model ho (sign fr.zodd).2 hb,hμ,←mul_assoc,←sq,quadraticChar_sq_one hb,one_mul]
  split
  · exact nodes_at ho hd ‹_›
  · exact naked_good ho _ (smooth_reduction ‹_›)

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open ReciprocalSums.EllipticCurves.Center.Receiver.Frey
