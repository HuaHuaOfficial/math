import DotsCMRamified
import DotsCMTowerProof

/-! CP348. Exact old axes on a ramified edge. A shear by 2N² keeps
all the tame translates, and the transported half-vector on the second
curve remains in the kernel modulo N. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate PeriodPair Velu
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors

variable {A : Type} [CommRing A] {p N n : ℕ} {f : Form p N}
    {o : Oriented A f} {π : A →+* ZMod N} {I : Ideal A}
    {H : AddSubgroup A} {y w v : A}

theorem Runs.at_level (h : Runs H y w) (hy : IsUnit (π y)) (hw : π w=0) :
    Runs (level π H) ((N:A)*y) w := by
  have hN : (N:A)*y ∈ H := by rw [←nsmul_eq_mul];exact H.nsmul_mem h.first _
  refine Runs.mk ⟨hN,show π ((N:A)*y)=0 by rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]⟩ ⟨h.second,hw⟩ ?_
  intro x hx
  obtain ⟨i,j,rfl⟩ := (h x).mp hx.1
  have hi := hx.2
  change π ((i:A)*y+(j:A)*w)=0 at hi
  rw [map_add,map_mul,map_mul,map_intCast,hw,mul_zero,add_zero] at hi
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd i N).mp
    (hy.mul_left_inj.mp (by rw [hi,zero_mul]))
  exact ⟨k,j,by rw [hk,Int.cast_mul,Int.cast_natCast];ring⟩

theorem coprime_level (f : Form p N) : p.Coprime N := by
  rw [Nat.coprime_iff_gcd_eq_one,←Nat.dvd_one]
  let d := p.gcd N
  have hd : d ∣ f.b^2 := (Nat.dvd_add_left (Nat.gcd_dvd_left p N)).mp
    (by rw [f.discr];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right p N) _) _)
  have h := Nat.dvd_gcd hd (Nat.gcd_dvd_right p N)
  rwa [(f.primitive.pow_left 2).gcd_eq_one] at h

theorem Flush.square (π : A →+* ZMod N) (hy : y∈I) : Flush π I ((N:A)^2*y) := by
  intro r _ hr
  have hπ : (N:A)∈RingHom.ker π := by rw [RingHom.mem_ker,map_natCast,ZMod.natCast_self]
  have ht : (N:A)∈RingHom.ker (Head.part π hr) := by
    rw [RingHom.mem_ker,map_natCast]; exact (CharP.cast_eq_zero_iff _ r _).mpr hr
  rw [sq,mul_assoc,mul_comm (N:A) y]
  exact Ideal.mul_mem_mul ht (Ideal.mul_mem_mul hy hπ)

theorem Flush.shear (h : Flush π I w) (hy : y∈I) (k : ℤ) :
    Flush π I (w+(k:A)*((N:A)^2*y)) := by
  intro r hr h'
  exact Ideal.add_mem _ (h r hr h') (Ideal.mul_mem_left _ _ (Flush.square π hy r hr h'))

theorem Flush.undo (h : Flush π I (rootMinus o*w)) (hw : w∈I) : Flush π I w := by
  obtain ⟨s,t,he'⟩ : IsCoprime (p:A) ((N:A)^2) := by
    simpa only [map_natCast,Nat.cast_pow,map_pow] using
      IsCoprime.map ((coprime_level f).pow_right 2).isCoprime (Int.castRingHom A)
  intro r h₁ h₂
  let K := RingHom.ker (Head.part π h₂) * (I * RingHom.ker π)
  have hp : (p:A)*w∈K := by
    simpa only [←mul_assoc,rootMinus_sq,neg_mul,neg_neg] using
      K.neg_mem (K.mul_mem_left (rootMinus o) (h r h₁ h₂))
  have ht := K.add_mem (K.mul_mem_left s hp)
    (K.mul_mem_left t (Flush.square π hw r h₁ h₂))
  rwa [←mul_assoc,←mul_assoc,←add_mul,he',one_mul] at ht

variable [NeZero N] [IsDedekindDomain A] [Fintype (ClassGroup A)] {S:DyadicAt p π}
    {D:Fibre S.e o (n+1)} {u:U (n+1)}

theorem make_fit (D:Fibre S.e o (n+1)) (hd:2∣N) (hi:Clean I N)
    (hy:IsUnit (π y)) (hv:π v=0) (hf:Flush π I (2*v))
    (hp:0<det (o.i y) (o.i (2*v))) (hr:Runs (D.orbit I u) y (2*v)) :
    Fits D I u y v := by
  have hl := hr.at_level hy (by rw [map_mul,hv,mul_zero])
  obtain ⟨h₁,h₂⟩ := twin_basis D hd (hi.smaller hd) u hy hr hl hv (half_out hr hp)
  exact ⟨hy,hv,hf,hp,hr,hl,h₁,h₂⟩

theorem Fits.turn (h : Fits D I u y v) (hd:2∣N) (hi:Clean I N) (a k:ℤ) :
    let z:=y+(a:A)*(2*v); Fits D I u z (v+(k:A)*((N:A)^2*z)) := by
  let z := y+(a:A)*(2*v)
  let w := v+(k:A)*((N:A)^2*z)
  have hz : IsUnit (π z) := by simp only [z,map_add,map_mul,h.ker,mul_zero,add_zero];exact h.unit
  have hw : π w=0 := by simp [w,h.ker]
  have hu : Runs (D.orbit I u) z (2*v) := (h.H.swap.shear a).swap
  have he : 2*w=2*v+(↑((2:ℤ)*k):A)*((N:A)^2*z) := by dsimp [w];push_cast;ring
  have hf : Flush π I (2*w) := he.symm ▸ h.all.shear ((D.mem_left _ _).mp hu.first).1 (2*k)
  have hp : 0<det (o.i z) (o.i (2*w)) := by
    have he' : 2*w=2*v+(↑((2:ℤ)*k*N^2):A)*z := by dsimp [w];push_cast;ring
    rw [he',map_add,map_mul,map_intCast]
    convert h.pos using 1
    simp only [z,map_add,map_mul,map_intCast,det,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im]
    ring
  apply make_fit D hd hi hz hw hf hp
  rw [show 2*w=2*v+(↑((2:ℤ)*k*N^2):A)*z by dsimp [w];push_cast;ring]
  exact hu.shear _


omit [Fintype (ClassGroup A)] [NeZero N] in
theorem Runs.unscale {α y' w':A} (rh:Runs (scale α H) y w)
    (hn:α≠0) (hy:α*y'=y) (hw:α*w'=w) : Runs H y' w' := by
  have undo : ∀ x:A, α*x∈scale α H → x∈H := by
    rintro x ⟨t,ht,he⟩
    exact (mul_left_cancel₀ hn (show α*t=α*x from he)) ▸ ht
  refine Runs.mk (undo _ (hy.symm ▸ rh.first)) (undo _ (hw.symm ▸ rh.second)) ?_
  intro x hx
  obtain ⟨i,j,he⟩ := (rh (α*x)).mp ⟨x,hx,rfl⟩
  refine ⟨i,j,mul_left_cancel₀ hn ?_⟩
  rw [he,←hy,←hw];ring

variable [CharZero A] [Fact p.Prime]

omit [NeZero N] [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A] [Fact p.Prime] in
theorem twice_root {w':A} (he:rootMinus o*w'=2*v) (ho:Odd p) :
    ∃ v':A, rootMinus o*v'=v ∧ 2*v'=w' := by
  obtain ⟨k,hk⟩ := ho
  have hk' : (p:A) = 2*(k:A)+1 := by rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  have he' := rootMinus_sq o
  refine ⟨((k:A)+1)*w'+rootMinus o*v,?_,?_⟩
  · linear_combination ((k:A)+1)*he + v*he' - v*hk'
  · linear_combination -(rootMinus o)*he + w'*he' - w'*hk'

omit [NeZero N] [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A] in
theorem det_rotate {z t:A} (hy:rootMinus o*z=(p:A)*y) (hw:rootMinus o*t=w)
    (h:0<det (o.i y) (o.i w)) : 0<det (o.i z) (o.i t) := by
  have hd : Complex.normSq (o.i (rootMinus o))*det (o.i z) (o.i t)=
      (p:ℝ)*det (o.i y) (o.i w) := by
    calc
      _ = det (o.i (rootMinus o*z)) (o.i (rootMinus o*t)) := by
        simp only [map_mul,det,Complex.normSq_apply,Complex.mul_re,Complex.mul_im];ring
      _ = _ := by rw [hy,hw,map_mul,map_natCast];simp [det];ring
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out:p.Prime).pos
  exact pos_of_mul_pos_right (hd.symm ▸ mul_pos hp h) (Complex.normSq_nonneg _)

theorem Fits.reverse (h:Fits D I u y v) (hd:2∣N) (hi:Clean I N) (ho:Odd p)
    (hr:Runs (scale (rootMinus o) (D.orbit I (-u))) ((p:A)*y) (2*v)) :
    ∃ z t:A, Fits D I (-u) z t ∧ rootMinus o*z=(p:A)*y ∧ rootMinus o*t=v := by
  obtain ⟨z,_,hz⟩ := hr.first
  change rootMinus o*z=(p:A)*y at hz
  obtain ⟨w',_,hw'⟩ := hr.second
  obtain ⟨t,ht,rfl⟩ := twice_root (o:=o) (v:=v) (w':=w') hw' ho
  have hw : rootMinus o*(2*t)=2*v := by rw [←ht];ring
  have rh := hr.unscale (rootMinus_ne o) hz hw
  have hu : IsUnit (π (rootMinus o)*π z) := by
    rw [←map_mul,hz,map_mul,map_natCast]
    exact ((ZMod.isUnit_iff_coprime _ _).mpr (coprime_level f)).mul h.unit
  obtain ⟨hu,hz'⟩ := IsUnit.mul_iff.mp hu
  have hk : π t=0 := hu.mul_right_inj.mp (by rw [←map_mul,ht,h.ker,mul_zero])
  have fl : Flush π I (2*t) := Flush.undo (o:=o) (by rw [hw];exact h.all)
      ((D.mem_left _ _).mp rh.second).1
  exact ⟨z,t,make_fit D hd hi hz' hk fl (det_rotate hz hw h.pos) rh,hz,ht⟩

theorem fit_pair [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] (D:Fibre S.e o (n+1))
    {J:(Ideal A)⁰} (ho:p%8=7) (hd:2∣N) (hi:Clean J.val N) (hp:Fans π)
    (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1) (u:U (n+1)) :
    ∃ y v z t:A, Fits D J.val u y v ∧ Fits D J.val (-u) z t ∧
         rootMinus o*z=(p:A)*y ∧ rootMinus o*t=v := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨y,v,hf⟩ := fits D (J:=J) ho hd hi hp u
  obtain ⟨hl,hr⟩ := rootMinus_bracket D u hu (hi.smaller hd) (nonZeroDivisors.ne_zero J.property)
  have hc : (↑((2:ℤ)*N^2):ZMod p)≠0 := by
    push_cast
    have hu' := (ZMod.isUnit_iff_coprime N p).mpr (coprime_level f).symm
    have ht := (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr hodd)
    exact mul_ne_zero (by simpa using ht.ne_zero) (pow_ne_zero _ hu'.ne_zero)
  obtain ⟨a,k,_,_,h₁,_⟩ := adapted hf.H hl hr hc
  let y' := y+(a:A)*(2*v)
  let v' := v+(k:A)*((N:A)^2*y')
  have hh : Fits D J.val u y' v' := hf.turn hd hi a k
  have hl' : Runs (scale (rootMinus o) (D.orbit J.val (-u))) ((p:A)*y') (2*v') := by
    rw [show 2*v'=2*v+((↑(k*((2:ℤ)*N^2)):A))*y' by dsimp [v'];push_cast;ring]
    exact h₁
  obtain ⟨z,t,hg,hz,ht⟩ := hh.reverse hd hi hodd hl'
  exact ⟨y',v',z,t,hh,hg,hz,ht⟩

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.coprime_level
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Flush.undo
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Fits.turn
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Fits.reverse
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.fit_pair
end

/-! CP349. Read the two elements of a digit fibre within ONE class
in charts z and p z, simultaneously with all the actual primitive
deletions and with one period normalisation. No class averaging here. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Filter Return Return.Landing
open AstraSelmer G5.AstraFrob DotsCurve.Good DotsCurve.TateImage
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open QSeries

variable {A : Type} [CommRing A] {p N n q : ℕ} {f : Form p N}
    {o : Oriented A f} {π : A →+* ZMod N} {m : ℚ} {b : ℕ → ℤ} {M : Model}
    [NeZero N] [CharZero A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {S : DyadicAt p π} {D : Fibre S.e o (n+1)} {R : Reps A N q}
    {τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)}
    [Fact p.Prime] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {L : PeriodPair} {α β : ℂ} {δ : ℚ}

def mate (j:Disk A n) : Disk A n := (j.1,-j.2)

theorem changed_pair (hd : 2∣N) (ho : p%8=7)
    (hfans : Fans π) (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1) (hτ : Acts D π R τ)
    (E : DotsCM.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))
    {hN : 1<N} (hm : m≠0) (hl : m≠1)
    (h : Param M m hN b (periodMap E he) ((δ:ℂ)/E.r))
    (hb : Allow N b) (ha : Safe D N M) (ιc : AA →+* ℂ) (j : Disk A (n+1))
    (hod : Odd p) :
    ∃ z : ℍ, Shape o (D.orbit (R.rep j.1).val j.2) z ∧
      Shape o (D.orbit (R.rep j.1).val (-j.2)) (multiple z p hod) ∧
      plain ιc m (Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) (tame N).toList j) =
        periodMap E he (variableAt E m N 0 (effective N δ) (qt z)) ∧
      plain ιc m (Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) (tame N).toList (mate j)) =
        periodMap E he (variableAt E m N 0 (effective N δ) (qt (multiple z p hod))) := by
  obtain ⟨y,v,s,t,hf,hg,hs,ht⟩ := fit_pair D (J:=R.rep j.1) ho hd (R.hN _) hfans hu j.2
  let z : ℍ := ⟨_,upper hf.pos⟩
  have hZ : o.i y=o.i (2*v)*(z:ℂ) := (mul_div_cancel₀ _ (det_ne hf.pos)).symm
  have hU : o.i s=o.i (2*t)*(multiple z p hod:ℂ) := by
    apply mul_left_cancel₀ (show o.i (rootMinus o)≠0 from fun h₀ =>
      rootMinus_ne o (o.inj (h₀.trans (map_zero o.i).symm)))
    change o.i (rootMinus o) * o.i s=o.i (rootMinus o)*(o.i (2*t)*((p:ℂ)*z))
    rw [←mul_assoc,←map_mul,←map_mul,hs,show rootMinus o*(2*t)=2*v by rw [←ht];ring,
      map_mul,map_natCast,hZ]
    ring
  refine ⟨z,hf.H.shape (det_ne hf.pos) hZ,hg.H.shape (det_ne hg.pos) hU,?_⟩
  have hr : From N ((tame N).toList++[]) := by
    intro r h₀
    simpa using h₀
  have hn : ((tame N).toList++[]).Nodup := by rw [List.append_nil];exact Finset.nodup_toList _
  have hc {j':Disk A (n+1)} {y' v':A} {z':ℍ} (hfit:Fits D (R.rep j'.1).val j'.2 y' v')
      (heq:o.i y'=o.i (2*v')*(z':ℂ)) :
      plain ιc m (Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) (tame N).toList j') =
        periodMap E he (variableAt E m N 0 (effective N δ) (qt z')) := by
    have hc := changed hm hl h ha hd hfans (all_genuine S ho hd D R ιc)
      hfit heq hu hτ (tame N).toList hr hn (Align.empty j')
    rw [List.prod_nil,pow_one] at hc
    exact hc.trans (point_scaled E he δ hb (NeZero.ne N) hd (qt_small z'.im_pos))
  exact ⟨hc (j':=j) hf hZ,hc (j':=mate j) hg hU⟩

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.changed_pair
end