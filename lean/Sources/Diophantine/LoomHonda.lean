import DotsLoomLens
import ReceiverCMHeckeQ

/-!
# Integral inverse of a depleted Legendre Euler primitive

The only data at a good prime is the original integral Euler recurrence.
At a deleted place (including 2) the scaled quartic itself provides
enough divisibility. The resulting germ has integer coefficients, not
coefficient-by-coefficient choices of p-adic lifts.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace DotsCurve.Loom.Jacobi.Lens
open PowerSeries DotsCurve.Loom.Jacobi.Germ Inert FrobProof TateImage
open scoped Classical

variable {a b:ℤ} {p:ℕ} [fp:Fact p.Prime]

def loc (p:ℕ) [Fact p.Prime] := PowerSeries.map (Int.castRingHom ℤ_[p])
lemma loc_C (z:ℤ) : loc p (C z) = C (z:ℤ_[p]) := by simp [loc]
lemma loc_coeff (f:ℤ⟦X⟧) (i:ℕ) : coeff i (loc p f) = ((coeff i f : ℤ) : ℤ_[p]) :=by
  simp [loc]
lemma loc_const (f:ℤ⟦X⟧) : constantCoeff (loc p f)=((constantCoeff f:ℤ):ℤ_[p]):=by
  rw [←coeff_zero_eq_constantCoeff_apply,loc_coeff,coeff_zero_eq_constantCoeff_apply]
lemma loc_D (f:ℤ⟦X⟧) : loc p (D f)=D (loc p f):=by
  ext n
  rw [loc_coeff,D_coeff,D_coeff,loc_coeff,Int.cast_mul,Int.cast_natCast]
lemma loc_euler (a:ℤ) (f:ℤ⟦X⟧) :
    loc p (euler p fp.out.ne_zero a f)=euler p fp.out.ne_zero a (loc p f):=by
  simp [loc,euler]

lemma interpret (g:Lens a b) (m c:ℤ_[p])
    (ha:c^2=4*(a:ℤ_[p])) (hb:m*c^2=4*(b:ℤ_[p])) :
    ∃r:Germ m,θ r=C c*loc p (ghost g) :=by
  have he:(loc p g.v)^2=quartic (C m) (C c * loc p g.u):=by
    rw [←map_pow,g.good]
    have h1:(C c)^2=4*loc p (C a):=by rw [←map_pow,ha,map_mul,map_ofNat,loc_C]
    have h2:C m*(C c)^2=4*loc p (C b):=by rw [←map_pow,←map_mul,hb,map_mul,map_ofNat,loc_C]
    simp only [quartic,map_mul,map_pow,map_sub,map_one,map_ofNat,mul_pow]
    rw [←mul_assoc (C m),h2,h1]
  let r:Germ m:=⟨C c*loc p g.u,loc p g.v,
    by rw [map_mul,loc_const,g.base,Int.cast_zero,mul_zero],
    by rw [loc_const,g.sign,Int.cast_one],he⟩
  refine ⟨r,θ_uniq _ _ ?_⟩
  change loc p g.v*(C c*loc p (ghost g))=D (C c*loc p g.u)
  rw [D_mul,D_C,zero_mul,zero_add,mul_left_comm,←map_mul,ghost_eq,loc_D]

lemma lower {R:Type} [CommRing R] {n:ℕ} (hn:0<n)
    {f g:R⟦X⟧} (hg:∀i<n,coeff i g=coeff i f) (a:ℤ) :
    coeff n (euler p fp.out.ne_zero a f)-coeff n (euler p fp.out.ne_zero a g)
      =coeff n f-coeff n g:=by
  have hn1:n/p<n:=Nat.div_lt_self hn fp.out.one_lt
  have hn2:n/p/p<n:=lt_of_le_of_lt (Nat.div_le_self _ _) hn1
  simp only [euler,map_add,map_sub,coeff_C_mul,coeff_expand,hg (n/p) hn1,hg (n/p/p) hn2]
  ring

def Regular (A:ℚ) (p:ℕ) [fp:Fact p.Prime] (f:ℤ⟦X⟧) :=
  ∀n:ℕ, p∣n → coeff n (euler p fp.out.ne_zero (pointTrace A p) f)=0

theorem good_local (g:Lens a b) {A:ℚ}
    (hp:2<p) {m c:ℤ_[p]} (hc:IsUnit c)
    (ha:c^2=4*(a:ℤ_[p])) (hb:m*c^2=4*(b:ℤ_[p]))
    (he:PadicInt.toZMod m=muBar A p) (hd:(E (muBar A p)).Δ≠0)
    {f:ℤ⟦X⟧} (hf:Regular A p f) {n:ℕ} (hn:0<n)
    (hg:∀i<n,coeff i (ghost g)=coeff i f) :
    (n:ℤ_[p]) ∣ ((coeff n f-coeff n (ghost g):ℤ):ℤ_[p]) :=by
  by_cases h:p∣n
  · obtain ⟨r,hr⟩:=interpret g m c ha hb
    have h₂:IsUnit (2:ℤ_[p]):=by
      simpa only [Nat.cast_ofNat] using
        unit_local (p:=p) (n:=2) (fun h'=> (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by omega) h'))
    have hθ:=true_euler hp PadicInt.toZMod (fun _=>principal) h₂ denominator he hd r n
    have hm:euler p fp.out.ne_zero (pointTrace A p) (θ r) =
        C c * loc p (euler p fp.out.ne_zero (pointTrace A p) (ghost g)):=by
      rw [hr,loc_euler]
      simp only [euler,map_mul,expand_C]
      ring
    rw [hm,coeff_C_mul,loc_coeff,hc.dvd_mul_left] at hθ
    rw [←lower (p:=p) hn hg (pointTrace A p),hf n h,zero_sub,Int.cast_neg]
    exact dvd_neg.mpr hθ
  exact (unit_local h).dvd

lemma deleted_form (g:Lens a b) {a₀ b₀:ℤ} (ha:a=(p:ℤ)^2*a₀) (hb:b=(p:ℤ)^2*b₀) :
    ∃ (σ:ℤ_[p]⟦X⟧→ₐ[ℤ_[p]]ℤ_[p]⟦X⟧) (B:ℤ_[p]⟦X⟧),
      σ X=C (p:ℤ_[p])*loc p g.u ∧ loc p (ghost g)=σ B*D (loc p g.u) :=by
  obtain ⟨r,hr⟩:=through a₀ b₀ (u:=X) constantCoeff_X
  let t:=C (p:ℤ_[p])*loc p g.u
  have ht:constantCoeff t=0:=by unfold t; rw [map_mul,loc_const,g.base,Int.cast_zero,mul_zero]
  let σ:ℤ_[p]⟦X⟧→ₐ[ℤ_[p]]ℤ_[p]⟦X⟧:=substAlgHom (R:=ℤ_[p]) (HasSubst.of_constantCoeff_zero' ht)
  have hσ:σ X=t:=substAlgHom_X _
  have hc (x:ℤ_[p]):σ (C x)=C x:=σ.commutes x
  have hs:constantCoeff (σ (loc p r.v))=1:=by
    rw [eq_shift_mul_X_add_const (loc p r.v),map_add,map_mul,hσ,hc,map_add,map_mul,
      ht,mul_zero,zero_add,constantCoeff_C,loc_const,r.sign,Int.cast_one]
  have hq:(σ (loc p r.v))^2=(loc p g.v)^2:=by
    rw [←map_pow,←map_pow,←map_pow,g.good,r.good,hr]
    simp only [map_mul,map_pow,map_sub,map_one,map_ofNat,loc_C,hc,
      show loc p X=X from PowerSeries.map_X _,hσ,t,ha,hb,Int.cast_natCast]
    ring
  have he:σ (loc p r.v)=loc p g.v:=by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with eq|eq
    · exact eq
    rw [eq,map_neg,loc_const,g.sign,Int.cast_one] at hs
    exact False.elim (two_ne_zero ((by linear_combination -hs) : (2:ℤ_[p])=0))
  have hi:IsUnit (loc p g.v):=isUnit_iff_constantCoeff.mpr (by rw [loc_const,g.sign,Int.cast_one];exact isUnit_one)
  refine ⟨σ,loc p (invOfUnit r.v 1),hσ,hi.mul_right_inj.mp ?_⟩
  rw [←map_mul,ghost_eq,loc_D,←mul_assoc,←he,←map_mul,←map_mul,mul_invOfUnit _ _ r.sign,
    map_one,map_one,one_mul]

theorem deleted_local (g:Lens a b) (ha:(p:ℤ)^2∣a) (hb:(p:ℤ)^2∣b)
    {f:ℤ⟦X⟧} (hf:∀n:ℕ,p∣n→coeff n f=0) (n:ℕ) :
    (n:ℤ_[p]) ∣ ((coeff n f-coeff n (ghost g):ℤ):ℤ_[p]) :=by
  by_cases h:p∣n
  · obtain ⟨a₀,ha⟩:=ha
    obtain ⟨b₀,hb⟩:=hb
    obtain ⟨σ,B,hσ,hs⟩:=deleted_form (p:=p) g ha hb
    let t:=C (p:ℤ_[p])*loc p g.u
    have ht:constantCoeff t=0:=by unfold t;rw [map_mul,loc_const,g.base,Int.cast_zero,mul_zero]
    have h1:C (p:ℤ_[p])∣t:=dvd_mul_right _ _
    have h2:σ B*D t=C (p:ℤ_[p])*loc p (ghost g):=by
      unfold t
      rw [D_mul,D_C,zero_mul,zero_add,hs,mul_left_comm]
    have hd:=primitive_div _ denominator σ hσ h1 ht n (n+1) B 0 (by omega)
    rw [pow_zero,mul_one,h2,coeff_C_mul,loc_coeff] at hd
    obtain ⟨c,hc⟩:=hd
    rw [mul_assoc] at hc
    rw [hf n h,zero_sub,Int.cast_neg]
    exact dvd_neg.mpr ⟨c,mul_left_cancel₀ (Nat.cast_ne_zero.mpr fp.out.ne_zero) hc⟩
  exact (unit_local h).dvd

/-- Euler input for any rational Legendre model; at a discarded
    place the rescaling is deep enough to absorb all denominators. -/
def AtPrime (a b:ℤ) (A:ℚ) (f:ℤ⟦X⟧) (p:ℕ) [Fact p.Prime] : Prop :=
    ((p:ℤ)^2∣a ∧ (p:ℤ)^2∣b ∧ (∀n:ℕ,p∣n→coeff n f=0)) ∨
    (2<p ∧ (E (muBar A p)).Δ≠0 ∧ Regular A p f ∧
      ∃m c:ℤ_[p],IsUnit c ∧ c^2=4*(a:ℤ_[p]) ∧ m*c^2=4*(b:ℤ_[p]) ∧
        PadicInt.toZMod m=muBar A p)

theorem honda {A:ℚ} {f:ℤ⟦X⟧} (hf:constantCoeff f=0)
    (hl:∀p:ℕ,∀[Fact p.Prime],AtPrime a b A f p) :
    ∃g:Lens a b,ghost g=f:=by
  apply shoot hf
  intro g n hn hg
  apply of_all_p hn
  intro p fp
  rcases hl p with ⟨ha,hb,hz⟩|⟨hp,hd,hr,m,c,hc,ha,hb,he⟩
  · exact deleted_local g ha hb hz n
  exact good_local g hp hc ha hb he hd hr hn hg


open DotsCurve.Center.Receiver.CM

def stream (A:ℚ) (N:ℕ) : ℤ⟦X⟧ := PowerSeries.mk (QSeries.a A N 0)
def leftScale (A:ℚ) (N:ℕ) : ℤ := (N:ℤ)^2*(A.den:ℤ)^2
def rightScale (A:ℚ) (N:ℕ) : ℤ := (N:ℤ)^2*(A.den:ℤ)*A.num

lemma stream_zero (A:ℚ) (N:ℕ) : constantCoeff (stream A N)=0:=by
  rw [←coeff_zero_eq_constantCoeff_apply,stream,coeff_mk,QSeries.a_zero]
lemma stream_one (A:ℚ) (N:ℕ) : coeff 1 (stream A N)=1:=by
  rw [stream,coeff_mk,QSeries.a_one]
lemma regular_stream (A:ℚ) {N:ℕ} (hp:¬p∣N) : Regular A p (stream A N):=by
  intro n hn
  obtain ⟨k,rfl⟩:=hn
  rw [euler,map_add,map_sub,coeff_C_mul,coeff_C_mul,coeff_expand_mul,coeff_expand_mul,coeff_expand]
  simp only [stream,coeff_mk,QSeries.a_good hp,Int.cast_id]
  by_cases h:p∣k
  · rw [ite_eq_left h,ite_eq_left h];ring
  rw [ite_eq_right h,ite_eq_right h];ring

lemma stream_at {A:ℚ} {N:ℕ} (hN:QSeries.supports A N) (p:ℕ) [fp:Fact p.Prime] :
    AtPrime (leftScale A N) (rightScale A N) A (stream A N) p :=by
  by_cases hp:p∣N
  · have h:(p:ℤ)^2∣(N:ℤ)^2:=pow_dvd_pow_of_dvd (by exact_mod_cast hp) _
    refine Or.inl ⟨dvd_mul_of_dvd_left h _,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _,?_⟩
    intro n hn
    obtain ⟨k,rfl⟩:=hn
    rw [stream,coeff_mk,QSeries.a_bad hp]
    simp
  have h:¬p∣QSeries.bad A:=fun e=>hp (hN p fp.out e)
  have h2:¬p∣2:=fun e=>h (e.trans (QSeries.bad_even A))
  have h₂:2<p:=lt_of_le_of_ne fp.out.two_le (fun e=>h2 (by rw [e]))
  have hd:¬p∣A.den:=fun e=>h (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e _) _) _)
  have hc:IsUnit ((2:ℤ_[p])*N*A.den):=
    ((show IsUnit (2:ℤ_[p]) by simpa only [Nat.cast_ofNat] using unit_local (p:=p) h2).mul
       (unit_local hp)).mul (unit_local hd)
  obtain ⟨z,hz⟩:=isUnit_iff_exists_inv.mp (unit_local hd)
  let m:ℤ_[p]:=A.num*z
  have hm:m*A.den=(A.num:ℤ_[p]):=by unfold m;rw [mul_assoc,mul_comm z,hz,mul_one]
  refine Or.inr ⟨h₂,QSeries.smooth_reduction h,regular_stream A hp,m,_,hc,?_,?_,?_⟩
  · unfold leftScale
    push_cast
    ring
  · unfold rightScale
    push_cast
    linear_combination (4*(N:ℤ_[p])^2*A.den)*hm
  have hu:(A.den:ZMod p)≠0:=mt (CharP.cast_eq_zero_iff (ZMod p) p _).mp hd
  apply (eq_div_iff hu).mpr
  simpa only [map_mul,map_natCast,map_intCast] using congrArg PadicInt.toZMod hm

/-- The exact project stream: no auxiliary Euler or local lifting hypothesis. -/
theorem integer_stream {A:ℚ} {N:ℕ} (hN:QSeries.supports A N) :
    ∃g:Lens (leftScale A N) (rightScale A N),ghost g=stream A N ∧ coeff 1 g.u=1:=by
  obtain ⟨g,hg⟩:=honda (A:=A) (stream_zero A N) (stream_at hN)
  refine ⟨g,hg,?_⟩
  have hd:X∣g.v-1:=X_dvd_iff.mpr (by simp [g.sign])
  have ht:X∣stream A N:=X_dvd_iff.mpr (stream_zero A N)
  have hk:X^2∣D g.u-stream A N:=by
    rw [←g.ghost_eq,hg,←sub_one_mul,sq]
    exact mul_dvd_mul hd ht
  have he:=X_pow_dvd_iff.mp hk 1 (by omega)
  simpa only [map_sub,D_coeff,Nat.cast_one,one_mul,stream_one,sub_eq_zero] using he

#print axioms integer_stream
#print axioms interpret
#print axioms good_local
#print axioms deleted_form
#print axioms deleted_local
#print axioms honda
end DotsCurve.Loom.Jacobi.Lens
end
