import ReciprocalSums.LevelStructures.CrossKQuota
import ReciprocalSums.LevelStructures.CrossKSupport
import ReciprocalSums.PrincipalSeries.Cone

/-! Honda integrality on the true two-root Euler stream. At every
discarded prime both scaled roots are divisible by the square of the
prime, even at 2. The good trace is computed prior to scaling. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Jacobi
open PowerSeries
open ReciprocalSums.EllipticCurves.Loom.Jacobi (Lens)
open ReciprocalSums.EllipticCurves.Loom.Jacobi.Germ (D D_mul D_C D_coeff euler)
open ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens (ghost ghost_eq loc loc_C loc_const loc_coeff loc_D
  loc_euler lower shoot of_all_p principal denominator unit_local deleted_local
  Cone tail image embed embed_zero tail_const)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open Germ
open scoped Classical
variable {a b:ℤ} {p:ℕ} [fp:Fact p.Prime]

lemma interpret (g:Lens a b) (l m c:ℤ_[p])
    (ha:l*c^2=4*(a:ℤ_[p])) (hb:m*c^2=4*(b:ℤ_[p])) :
    ∃r:Germ l m,θ r=C c*loc p (ghost g) :=by
  have he:(loc p g.v)^2=quartic (C l) (C m) (C c * loc p g.u):=by
    rw [←map_pow,g.good]
    have h1:C l*(C c)^2=4*loc p (C a):=by rw [←map_pow,←map_mul,ha,map_mul,map_ofNat,loc_C]
    have h2:C m*(C c)^2=4*loc p (C b):=by rw [←map_pow,←map_mul,hb,map_mul,map_ofNat,loc_C]
    simp only [quartic,map_mul,map_pow,map_sub,map_one,map_ofNat,mul_pow]
    rw [←mul_assoc (C l),←mul_assoc (C m),h2,h1]
  let r:Germ l m:=⟨C c*loc p g.u,loc p g.v,
    by rw [map_mul,loc_const,g.base,Int.cast_zero,mul_zero],
    by rw [loc_const,g.sign,Int.cast_one],he⟩
  refine ⟨r,θ_uniq _ _ ?_⟩
  change loc p g.v*(C c*loc p (ghost g))=D (C c*loc p g.u)
  rw [D_mul,D_C,zero_mul,zero_add,mul_left_comm,←map_mul,ghost_eq,loc_D]

variable {α β:ℚ}

def Regular (A B:ℚ) (p:ℕ) [fp:Fact p.Prime] (f:ℤ⟦X⟧) :=
  ∀n:ℕ, p∣n → coeff n (euler p fp.out.ne_zero (Series.pointTrace (E A B) p) f)=0

theorem good_local (g:Lens a b)
    (hp:2<p) {l m c:ℤ_[p]} (hc:IsUnit c)
    (ha:l*c^2=4*(a:ℤ_[p])) (hb:m*c^2=4*(b:ℤ_[p]))
    (h₁:PadicInt.toZMod l=muBar α p) (h₂':PadicInt.toZMod m=muBar β p)
    (hcov:¬p∣Series.cover α β) (ha₀:α≠0) (hb₀:β≠0) (hab:α≠β)
    {f:ℤ⟦X⟧} (hf:Regular α β p f) {n:ℕ} (hn:0<n)
    (hg:∀i<n,coeff i (ghost g)=coeff i f) :
    (n:ℤ_[p]) ∣ ((coeff n f-coeff n (ghost g):ℤ):ℤ_[p]) :=by
  by_cases h:p∣n
  · obtain ⟨r,hr⟩:=interpret g l m c ha hb
    have h₂:IsUnit (2:ℤ_[p]):=by
      simpa only [Nat.cast_ofNat] using
        unit_local (p:=p) (n:=2) (fun h'=> (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by omega) h'))
    obtain ⟨hd,hrep⟩:=Series.away ha₀ hb₀ hab hcov
    have ht:Series.pointTrace (E α β) p=Series.trace (muBar α p) (muBar β p):=by
      rw [Series.pointTrace,hrep];rfl
    have hθ:=true_euler hp PadicInt.toZMod (fun _=>principal) h₂ denominator h₁ h₂' hd r n
    rw [←ht] at hθ
    have hm:euler p fp.out.ne_zero (Series.pointTrace (E α β) p) (θ r) =
        C c * loc p (euler p fp.out.ne_zero (Series.pointTrace (E α β) p) (ghost g)):=by
      rw [hr,loc_euler]
      simp only [euler,map_mul,expand_C]
      ring
    rw [hm,coeff_C_mul,loc_coeff,hc.dvd_mul_left] at hθ
    rw [←lower (p:=p) hn hg (Series.pointTrace (E α β) p),hf n h,zero_sub,Int.cast_neg]
    exact dvd_neg.mpr hθ
  exact (unit_local h).dvd

def stream (A B:ℚ) (N:ℕ) : ℤ⟦X⟧ := PowerSeries.mk (Series.a (E A B) N 0)
def leftScale (A B:ℚ) (N:ℕ) : ℤ := (N:ℤ)^2*((A.den:ℤ)*A.num*(B.den:ℤ)^2)
def rightScale (A B:ℚ) (N:ℕ) : ℤ := leftScale B A N

lemma stream_zero (A B:ℚ) (N:ℕ) : constantCoeff (stream A B N)=0:=by
  rw [←coeff_zero_eq_constantCoeff_apply,stream,coeff_mk,Series.a_zero]
lemma stream_one (A B:ℚ) (N:ℕ) : coeff 1 (stream A B N)=1:=by
  rw [stream,coeff_mk,Series.a_one]
lemma regular_stream (A B:ℚ) {N:ℕ} (hp:¬p∣N) : Regular A B p (stream A B N):=by
  intro n hn
  obtain ⟨k,rfl⟩:=hn
  rw [euler,map_add,map_sub,coeff_C_mul,coeff_C_mul,coeff_expand_mul,coeff_expand_mul,coeff_expand]
  simp only [stream,coeff_mk,Series.a_good hp,Int.cast_id]
  by_cases h:p∣k
  · rw [ite_eq_left h,ite_eq_left h];ring
  rw [ite_eq_right h,ite_eq_right h];ring


lemma integral_root {A:ℚ} (hd:¬p∣A.den) :
    ∃m:ℤ_[p],m*A.den=(A.num:ℤ_[p]) ∧ PadicInt.toZMod m=muBar A p := by
  obtain ⟨z,hz⟩:=isUnit_iff_exists_inv.mp (unit_local hd)
  let m:ℤ_[p]:=A.num*z
  have hm:m*A.den=(A.num:ℤ_[p]):=by unfold m;rw [mul_assoc,mul_comm z,hz,mul_one]
  refine ⟨m,hm,?_⟩
  have hu:(A.den:ZMod p)≠0:=mt (CharP.cast_eq_zero_iff (ZMod p) p _).mp hd
  apply (eq_div_iff hu).mpr
  simpa only [map_mul,map_natCast,map_intCast] using congrArg PadicInt.toZMod hm

theorem realize (ha:α≠0) (hb:β≠0) (hab:α≠β) {N:ℕ} (hs:Series.cover α β∣N) :
    ∃g:Lens (leftScale α β N) (rightScale α β N), ghost g=stream α β N :=by
  apply shoot (stream_zero α β N)
  intro g n hn hg
  apply of_all_p hn
  intro p fp
  by_cases hp:p∣N
  · have h:(p:ℤ)^2∣(N:ℤ)^2:=pow_dvd_pow_of_dvd (by exact_mod_cast hp) _
    refine deleted_local g (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left h _) ?_ n
    intro j hj
    obtain ⟨k,rfl⟩:=hj
    rw [stream,coeff_mk,Series.a_bad hp]
    simp
  have h:¬p∣Series.cover α β:=fun e=>hp (e.trans hs)
  have h' := h
  simp only [Series.cover,fp.out.dvd_mul,not_or] at h'
  obtain ⟨⟨⟨⟨h2,hd⟩,hd'⟩,_⟩,_⟩ := h'
  have h₂:2<p:=lt_of_le_of_ne fp.out.two_le (fun e=>h2 (by rw [e]))
  have hc:IsUnit ((2:ℤ_[p])*N*α.den*β.den):=
    (((show IsUnit (2:ℤ_[p]) by simpa only [Nat.cast_ofNat] using unit_local (p:=p) h2).mul
       (unit_local hp)).mul (unit_local hd)).mul (unit_local hd')
  obtain ⟨l,hl,hl'⟩:=integral_root hd
  obtain ⟨m,hm,hm'⟩:=integral_root hd'
  refine good_local g h₂ hc ?_ ?_ hl' hm' h ha hb hab (regular_stream α β hp) hn hg
  · unfold leftScale
    push_cast
    linear_combination (4*(N:ℤ_[p])^2*(α.den:ℤ_[p])*(β.den:ℤ_[p])^2)*hl
  unfold rightScale leftScale
  push_cast
  linear_combination (4*(N:ℤ_[p])^2*(β.den:ℤ_[p])*(α.den:ℤ_[p])^2)*hm

theorem integer_stream {A B:ℚ} {N:ℕ} (ha:A≠0) (hb:B≠0) (hab:A≠B) (hN:Series.cover A B∣N) :
    ∃g:Lens (leftScale A B N) (rightScale A B N),ghost g=stream A B N ∧ coeff 1 g.u=1:=by
  obtain ⟨g,hg⟩:=realize ha hb hab hN
  refine ⟨g,hg,?_⟩
  have hd:X∣g.v-1:=X_dvd_iff.mpr (by simp [g.sign])
  have ht:X∣stream A B N:=X_dvd_iff.mpr (stream_zero A B N)
  have hk:X^2∣D g.u-stream A B N:=by
    rw [←g.ghost_eq,hg,←sub_one_mul,sq]
    exact mul_dvd_mul hd ht
  have he:=X_pow_dvd_iff.mp hk 1 (by omega)
  simpa only [map_sub,D_coeff,Nat.cast_one,one_mul,stream_one,sub_eq_zero] using he


variable {R:Type} [CommRing R]
theorem integer_cone {A B:ℚ} {N:ℕ} (ha:A≠0) (hb:B≠0) (hab:A≠B) (hN:Series.cover A B∣N) :
    ∃x:ℤ⟦X⟧,constantCoeff x=1 ∧
      Cone (4*C (leftScale A B N)) (4*C (rightScale A B N)) (tail (stream A B N)) x :=by
  obtain ⟨g,hg,h1⟩:=integer_stream ha hb hab hN
  simpa only [hg] using image g h1

theorem integral_of_cone [IsDomain R] [CharZero R] {A B:ℚ} {N:ℕ} (ha:A≠0) (hb:B≠0) (hab:A≠B)
    (hN:Series.cover A B∣N) {x:R⟦X⟧}
    (hx0:constantCoeff x=1)
    (hx:Cone (embed R (4*C (leftScale A B N))) (embed R (4*C (rightScale A B N)))
      (embed R (tail (stream A B N))) x) :
    ∃X:ℤ⟦X⟧,x=embed R X:=by
  obtain ⟨u,hu,he⟩:=integer_cone ha hb hab hN
  have hh:constantCoeff (embed R (tail (stream A B N)))=1:=by
    rw [embed_zero,tail_const,stream_one,Int.cast_one]
  exact ⟨u,hx.unique he.embed_int hh hx0 (by rw [embed_zero,hu,Int.cast_one])⟩


end ReciprocalSums.CrossPrime.Triad.Jacobi
