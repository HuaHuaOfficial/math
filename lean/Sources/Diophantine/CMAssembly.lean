import DotsCMTwinCRT

/-! CP331. Actual dual chart on each point of the disk. The auxiliary
parameter is taken on H, not on the other end L of the level arrow:
L=⟨N y,w⟩⊆H=⟨y,w⟩, z=y/w. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate PeriodPair Velu
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A : Type} [CommRing A] {p N n q : ℕ} {f : Form p N}
    {o : Oriented A f} {π : A →+* ZMod N} {I : Ideal A} {y w v : A}

def det (x y : ℂ) := x.im*y.re-x.re*y.im
theorem det_ne {x y : ℂ} (h : 0<det x y) : y≠0 := by
  rintro rfl
  simp [det] at h

theorem upper {x y : ℂ} (h : 0<det x y) : 0<(x/y).im := by
  rw [Complex.div_im,←sub_div]
  exact div_pos h (Complex.normSq_pos.mpr (det_ne h))

theorem independent {y w : A} (h : 0<det (o.i y) (o.i w))
    {i j : ℤ} (he : (i:A)*y+(j:A)*w=0) : i=0 ∧ j=0 := by
  have hp := congrArg o.i he
  rw [map_zero,map_add,map_mul,map_mul,map_intCast,map_intCast] at hp
  have hr := congrArg Complex.re hp
  have hi := congrArg Complex.im hp
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,Complex.zero_re,Complex.zero_im,zero_mul,
    sub_zero,add_zero] at hr hi
  have hu : (i:ℝ)*det (o.i y) (o.i w)=0 := by
    unfold det;linear_combination (o.i w).re*hi-(o.i w).im*hr
  have ht : (j:ℝ)*det (o.i y) (o.i w)=0 := by
    unfold det;linear_combination (o.i y).im*hr-(o.i y).re*hi
  exact ⟨Int.cast_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right h.ne'),
    Int.cast_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right h.ne')⟩

theorem half_out {H : AddSubgroup A} (hH : Runs H y (2*v))
    (h : 0<det (o.i y) (o.i (2*v))) : v∉H := by
  intro hv
  obtain ⟨i,j,hij⟩ := (hH v).1 hv
  have hx : ((2*i:ℤ):A)*y+((2*j-1:ℤ):A)*(2*v)=0 := by
    push_cast
    linear_combination -2*hij
  have hj := (independent h hx).2
  omega

theorem first_unit {H : AddSubgroup A} (hc : covered π H) (hH : Runs H y w) (hw : π w=0) :
    IsUnit (π y) := by
  obtain ⟨x,hx,h⟩ := hc 1
  obtain ⟨i,j,rfl⟩ := (hH x).1 hx
  rw [map_add,map_mul,map_mul,map_intCast,hw,mul_zero,add_zero] at h
  exact ⟨⟨π y,i,(mul_comm _ _).trans h,h⟩,rfl⟩

private theorem initial_axes [NeZero N] {L M : PeriodPair} {H : AddSubgroup A}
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

variable [NeZero N] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {S : DyadicAt p π} (D : Fibre S.e o (n+1))

structure Fits (I : Ideal A) (u : U (n+1)) (y v : A) : Prop where
  unit : IsUnit (π y)
  ker : π v=0
  all : Flush π I (2*v)
  pos : 0<det (o.i y) (o.i (2*v))
  H : Runs (D.orbit I u) y (2*v)
  L : Runs (level π (D.orbit I u)) ((N:A)*y) (2*v)
  H' : Runs (D.orbit I (flip (n+1)*u)) (y+v) (2*v)
  L' : Runs (level π (D.orbit I (flip (n+1)*u))) ((N:A)*(y+v)) (2*v)

theorem fits {J : (Ideal A)⁰} [CharZero A] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fact p.Prime]
    (ho : p%8=7) (hd : 2∣N) (hi : Clean J.val N) (hp : Fans π) (u : U (n+1)) :
    ∃ y v:A, Fits D J.val u y v := by
  obtain ⟨⟨L,hL,_⟩,⟨M,hM,_⟩,_⟩ := Lambda.pair J S ho (NeZero.pos N) hd D hi u
  have hN : 1<N := Nat.le_of_dvd (NeZero.pos N) hd
  obtain ⟨y,w,hy,hor,hH,hT⟩ := initial_axes (o:=o) hN (D.cover π hd hi u) hL hM
  have hw : ∃v:A, 2*v=w := by
    have hh := hT.second
    obtain ⟨t,ht⟩ := hd
    rw [←descendant_top o S.e J.val D u] at hh
    have hv := Head.factor o S (h:=1) (Q:=t) (by simpa using ht)
      ⟨t,ht⟩ (hi.smaller ⟨t,ht⟩) (Tate.lift u).isUnit (n+1+1)
    unfold descendant at hh
    rw [hv] at hh
    obtain ⟨v,_,hv⟩ := hh
    exact ⟨v,by simpa using hv⟩
  obtain ⟨k,v,hv,hπ,hf⟩ := all_shear hi ((D.mem_left _ _).mp hH.first).1 hy
    ((D.mem_left _ _).mp hH.second).1 (y:=y) (w:=w) (π:=π) hT.second.2 hd hw hp
  have hh : Runs (D.orbit J.val u) y (2*v) := by
    rw [←hv]
    simpa only [Int.cast_natCast,Nat.cast_mul,Int.cast_mul] using hH.shear ((N*k:ℕ):ℤ)
  have hl : Runs (level π (D.orbit J.val u)) ((N:A)*y) (2*v) := by
    rw [←hv,show (N:A)*k*y=(k:A)*((N:A)*y) by ring]
    simpa only [Int.cast_natCast] using hT.shear (k:ℤ)
  have hor' : 0<det (o.i y) (o.i (2*v)) := by
    rw [←hv,map_add,map_mul,map_mul,map_natCast,map_natCast]
    convert hor using 1
    simp only [det,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.natCast_re,Complex.natCast_im];ring
  obtain ⟨h₁,h₂⟩ := twin_basis D hd (hi.smaller hd) u hy hh hl hπ (half_out hh hor')
  exact ⟨y,v,hy,hπ,hf,hor',hh,hl,h₁,h₂⟩

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.independent
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.half_out
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.fits
end


/-! CP332–333. The same adapted basis after arbitrary distinct tame
translates. The source must be multiplied by the true ideal, not cut
against the old level a second time. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {N r : ℕ} {π : A →+* ZMod N}
    {I J : Ideal A} {y w : A} {s : List ℕ}

def twig (π : A →+* ZMod N) (r : ℕ) :=
  if h : r∣N then RingHom.ker (Head.part π h) else ⊤

def branch (π : A →+* ZMod N) (s : List ℕ) := (s.map (twig π)).prod

theorem branch_cons (π : A →+* ZMod N) (r : ℕ) (s : List ℕ) :
    branch π (r::s)=twig π r * branch π s := by simp [branch]

theorem tame_prime (h : r∈tame N) : Nat.Prime r ∧ r∣N :=
  let hc := Nat.mem_primeFactors.mp (Finset.mem_erase.mp h).2
  ⟨hc.1,hc.2.1⟩

theorem branch_le (π : A →+* ZMod N) (h : r∈s) : branch π s ≤ twig π r := by
  induction s with
  | nil => simp at h
  | cons t s ih =>
    rw [branch_cons]
    rcases List.mem_cons.mp h with ht|ht
    · subst t;exact Ideal.mul_le_left
    exact Ideal.mul_le_right.trans (ih ht)

theorem prod_mem (π : A →+* ZMod N) (s : List ℕ) : (s.prod:A)∈branch π s := by
  induction s with
  | nil => simp [branch]
  | cons t s ih =>
    rw [List.prod_cons,Nat.cast_mul,branch_cons]
    refine Ideal.mul_mem_mul ?_ ih
    unfold twig
    split <;> simp

def From (N : ℕ) (s : List ℕ) : Prop := ∀ r∈s, r∈tame N

theorem From.tail (h : From N (r::s)) : From N s :=
  fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem From.coprime (h : From N (r::s)) (hd : (r::s).Nodup) : r.Coprime s.prod := by
  have hp := (tame_prime (h _ List.mem_cons_self)).1
  exact Nat.coprime_list_prod_right_iff.mpr fun t ht =>
    (Nat.coprime_primes hp (tame_prime (h.tail _ ht)).1).mpr (by
      rintro rfl;exact (List.nodup_cons.mp hd).1 ht)

theorem From.divide (h : From N s) (hd : s.Nodup) {i:ℤ} (hi : ∀r∈s, (r:ℤ)∣i) :
    (s.prod:ℤ)∣i := by
  induction s with
  | nil => simp
  | cons r s ih =>
    rw [List.prod_cons,Nat.cast_mul]
    exact (h.coprime hd).isCoprime.mul_dvd (hi _ List.mem_cons_self)
      (ih h.tail (List.nodup_cons.mp hd).2 (fun t ht => hi t (List.mem_cons_of_mem _ ht)))

theorem Flush.along (hf : Flush π I w) (hw : w ∈ I*RingHom.ker π)
    (h : From N s) (hd : s.Nodup) :
    w ∈ branch π s * (I*RingHom.ker π) := by
  induction s with
  | nil => simpa [branch] using hw
  | cons r s ih =>
    have h₁ := h _ List.mem_cons_self
    have hv : w ∈ twig π r * (I*RingHom.ker π) := by
      rw [twig,dite_eq_left (tame_prime h₁).2]
      exact hf r h₁ _
    have ha := ih h.tail (List.nodup_cons.mp hd).2
    have hr : (r:A)∈twig π r := by rw [twig,dite_eq_left (tame_prime h₁).2];simp
    have h₀ := Ideal.mul_mem_mul hr ha
    have h₂ := Ideal.mul_mem_mul (prod_mem π s) hv
    rw [←mul_assoc] at h₀
    rw [←mul_assoc,mul_comm (branch π s) (twig π r)] at h₂
    rw [branch_cons]
    obtain ⟨a,b,hab⟩ := (h.coprime hd).cast (R:=A)
    convert ((twig π r * branch π s)*(I*RingHom.ker π)).add_mem
      (Ideal.mul_mem_left _ a h₀) (Ideal.mul_mem_left _ b h₂) using 1
    linear_combination -w*hab

theorem detect_lower {i:ℤ} (hu : IsUnit (π y)) (h : r∣N)
    (hi : (i:A)*y∈twig π r) : (r:ℤ)∣i := by
  rw [twig,dite_eq_left h,RingHom.mem_ker,map_mul,map_intCast] at hi
  have hy : IsUnit (Head.part π h y) := hu.map (ZMod.castHom h (ZMod r))
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd i r).mp
  exact hy.mul_left_inj.mp (by rw [hi,zero_mul])

theorem detect_upper [NeZero N] [IsDomain A] [CharZero A] {i:ℤ} (hu : IsUnit (π y))
    (hp : Fans π) (hr : r∈tame N)
    (hi : (i:A)*((N:A)*y)∈twig π r * RingHom.ker π) : (r:ℤ)∣i := by
  obtain ⟨hrn,P,he⟩ := hp r hr
  obtain ⟨d,hn⟩ := hrn
  have hb := Head.div_left hn
  rw [twig,dite_eq_left hb,←he] at hi
  obtain ⟨x,hx,hx'⟩ := P.onto 1 0
  have hz := Ideal.mul_mem_mul (show x ∈ RingHom.ker P.r from hx') hi
  rw [←mul_assoc,mul_comm (RingHom.ker P.r),P.horizontal_mul] at hz
  obtain ⟨z,hz,h₀⟩ := Ideal.mem_span_singleton_mul.mp hz
  have hr' : (r:A)≠0 := Nat.cast_ne_zero.mpr (tame_prime hr).1.ne_zero
  have hh : z=(d:A)*(i*x*y) := by
    apply mul_left_cancel₀ hr'
    rw [h₀,show (N:A)=(r:A)*d from by rw [hn,Nat.cast_mul]];ring
  rw [RingHom.mem_ker,hh,Head.divide π hn hb,←he,map_mul,map_mul,map_intCast,hx,mul_one] at hz
  refine detect_lower hu hb ?_
  rwa [twig,dite_eq_left hb,RingHom.mem_ker,←he,map_mul,map_intCast]

variable {p n : ℕ} {f : Form p N} {o : Oriented A f} {e : A →+* ℤ_[2]}
    {D : Fibre e o n} {u : U n}

theorem Runs.translated (h : Runs (D.orbit I u) y w)
    (hf : w ∈ branch π s * I) (hs : From N s) (hd : s.Nodup)
    (hb : ∀i:ℤ, ∀r∈s, (i:A)*y∈twig π r * I → (r:ℤ)∣i) :
    Runs (D.orbit (branch π s * I) u) ((s.prod:A)*y) w := by
  have hw' := (D.mem_left _ _).mp h.second
  have hy' := (D.mem_left _ _).mp h.first
  have hw : w∈D.orbit (branch π s * I) u := (D.mem_left _ _).mpr ⟨hf,hw'.2⟩
  have hy : (s.prod:A)*y∈D.orbit (branch π s * I) u := by
    refine (D.mem_left _ _).mpr ⟨Ideal.mul_mem_mul (prod_mem π s) hy'.1,?_⟩
    rw [map_mul,map_mul,map_natCast,map_natCast,hy'.2,mul_left_comm]
  refine Runs.mk hy hw ?_
  intro x hx
  obtain ⟨h₁,h₂⟩ := (D.mem_left _ _).mp hx
  have hx₀ : x ∈ D.orbit I u := (D.mem_left _ _).mpr ⟨Ideal.mul_le_right h₁,h₂⟩
  obtain ⟨i,j,rfl⟩ := (h _).mp hx₀
  have hi : (i:A)*y∈branch π s * I := by
    simpa only [add_sub_cancel_right] using (branch π s * I).sub_mem h₁
      ((branch π s * I).mul_mem_left (j:A) hf)
  obtain ⟨k,hk⟩ := hs.divide hd (i:=i) (fun r hr => hb i r hr
    ((Ideal.mul_mono_left (branch_le π hr)) hi))
  exact ⟨k,j,by rw [hk,Int.cast_mul,Int.cast_natCast];ring⟩

variable [NeZero N] [IsDomain A] [CharZero A]

theorem translate_both (hi : Clean I N) (hf : Flush π I w)
    (hH : Runs (D.orbit I u) y w) (hL : Runs (level π (D.orbit I u)) ((N:A)*y) w)
    (hu : IsUnit (π y)) (hp : Fans π) (hs : From N s) (hd : s.Nodup) :
    Runs (D.orbit (branch π s * I) u) ((s.prod:A)*y) w ∧
    Runs (D.orbit (branch π s * I * RingHom.ker π) u) ((N:A)*((s.prod:A)*y)) w := by
  have h₀ : level π (D.orbit I u) = D.orbit (I*RingHom.ker π) u := by
    rw [hi.ker_inf];exact D.toSplit.same_line π _
  rw [h₀] at hL
  have hw := hf.along ((D.mem_left _ _).mp hL.second).1 hs hd
  rw [←mul_assoc] at hw
  refine ⟨Runs.translated hH (Ideal.mul_le_left hw) hs hd ?_,?_⟩
  · intro i r hr hy
    exact detect_lower hu (tame_prime (hs _ hr)).2 (Ideal.mul_le_left hy)
  rw [mul_assoc (branch π s) I,mul_left_comm (N:A) (s.prod:A)]
  rw [mul_assoc] at hw
  refine Runs.translated hL hw hs hd ?_
  intro i r hr hy
  exact detect_upper hu hp (hs _ hr) ((Ideal.mul_mono_right Ideal.mul_le_right) hy)

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Flush.along
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.detect_upper
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Runs.translated
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.translate_both
end


/-! CP334. A true translate of the old disk is also a translate
after every further horizontal ideal multiplication and every twist
of the dyadic unit. No assertion of Galois reciprocity is used. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Ideal
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    {p N n q r : ℕ} {f : Form p N} {o : Oriented A f}
    {π : A →+* ZMod N} {e : A →+* ℤ_[2]} {D : Fibre e o n}
    {I J : (Ideal A)⁰} {R : Reps A N q}

/-- Unlike ordinary normalization, the same k handles all
additional multiplier ideals, even if they meet ker π. -/
theorem normalize_all (D : Fibre e o n) (π : A →+* ZMod N)
    (hi : Clean I.val 2) (hj : Clean J.val 2)
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ∃ k : U n, ∀ T : Ideal A, ∀ u : U n,
      D.marked π (T*I.val) u = D.marked π (T*J.val) (k*u) := by
  obtain ⟨x,y,hl,hr,hy₁,hy₂,he⟩ := D.clear hi hj h
  have hx : o.i x ≠ 0 := by
    intro h'
    have h₀ := o.inj (h'.trans (map_zero _).symm)
    rw [h₀,map_zero] at hl;exact hl.ne_zero rfl
  have hy : y ≠ 0 := fun h' => (zero_ne_one : (0:ZMod (2^(n+2))) ≠ 1)
    (by rw [h',map_zero] at hy₂;exact hy₂)
  have hy' : o.i y ≠ 0 := fun h' => hy (o.inj (h'.trans (map_zero _).symm))
  have sc (L M : AddSubgroup A) (he' : scale x L = scale y M) :
      scale ((o.i y)⁻¹ * o.i x) (L.map o.i.toAddMonoidHom) = M.map o.i.toAddMonoidHom := by
    rw [←scale_mul,scale_image,he',←scale_image,scale_mul,inv_mul_cancel₀ hy',scale_one]
  refine ⟨hl.unit*hr.unit⁻¹,fun T u => ?_⟩
  have he' : span {x}*(T*I.val) = span {y}*(T*J.val) := by
    rw [mul_left_comm (span {x}),he,mul_left_comm T]
  rw [mul_right_comm hl.unit]
  apply Quotient.sound
  refine ⟨_,mul_ne_zero (inv_ne_zero hy') hx,sc _ _ ?_,sc _ _ ?_⟩
  · exact D.transport hl hr hy₁ hy₂ (by rw [← mul_assoc,he',mul_assoc]) u
  exact D.transport hl hr hy₁ hy₂ he' u

variable [Fintype (ClassGroup A)]

theorem translate_all {c : ℤ_[2]} {σ : Disk A n ≃ Disk A n}
    (hd : 2∣N) (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
    (hJ : Clean J.val 2) (h : D.Translates π R J.val c σ)
    (d : Disk A n) (T : Ideal A) (u : U n) :
    D.marked π (T*(R.rep (σ d).1).val) (u*(σ d).2) =
      D.marked π (T*(J.val*(R.rep d.1).val)) (u*d.2) := by
  let t := ClassGroup.mk0 J * d.1
  have hc : ClassGroup.mk0 (J*R.rep d.1)=ClassGroup.mk0 (R.rep t) := by
    rw [map_mul,R.at_class,R.at_class]
  obtain ⟨k,hk⟩ := normalize_all D π (I:=J*R.rep d.1) (J:=R.rep t)
    (hJ.mul_left ((R.hN _).smaller hd)) ((R.hN _).smaller hd) hc
  have h₀ : σ d = (t,k*d.2) := by
    apply D.distinct π R hd hu
    have ht := hk 1 d.2
    rw [one_mul,one_mul] at ht
    rw [(h d).1,D.transform_eq π (R.hN _) hJ]
    change _ = point π o (D.orbit (R.rep t).val (k*d.2))
    rw [←D.clean_eq π (R.hN _)]
    exact ht
  rw [h₀]
  change D.marked π (T*(R.rep t).val) (u*(k*d.2)) = _
  rw [mul_left_comm u k]
  exact (hk T _).symm

variable {τ : ℕ → Disk A n ≃ Disk A n}

def Acts (D : Fibre e o n) (π : A →+* ZMod N) (R : Reps A N q)
    (τ : ℕ → Disk A n ≃ Disk A n) : Prop :=
  ∀r∈tame N, ∃ b : ℤ_[2], D.Translates π R (twig π r) b (τ r).symm

def Align (D : Fibre e o n) (π : A →+* ZMod N) (R : Reps A N q)
    (d d' : Disk A n) (s : List ℕ) : Prop :=
  ∀ (T : Ideal A) (u : U n), D.marked π (T*(R.rep d'.1).val) (u*d'.2) =
    D.marked π (T*(branch π s*(R.rep d.1).val)) (u*d.2)

omit [Fintype (ClassGroup A)] in
theorem Align.empty (d : Disk A n) : Align D π R d d [] := by
  intro T u
  simp [branch]

variable [CharZero A] {d d' : Disk A n} {s : List ℕ}

theorem Align.extend (h : Align D π R d d' s) (ha : Acts D π R τ)
    (hd : 2∣N) (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1)
    (hr : r∈tame N) :
    Align D π R d ((τ r).symm d') (r::s) := by
  obtain ⟨b,hb⟩ := ha r hr
  have hd' := (tame_prime hr).2
  rw [twig,dite_eq_left hd'] at hb
  let _ : Fact r.Prime := ⟨(tame_prime hr).1⟩
  let K := Split.ideal (Head.part π hd')
  have hj : Clean K.val 2 := clean_odd (tame_odd hr) (Head.part π hd')
  intro T u
  have h' := translate_all (J:=K) hd hu hj hb d' T u
  rw [h',branch_cons,twig,dite_eq_left hd']
  change D.marked π (T*(K.val*(R.rep d'.1).val)) _ =
    D.marked π (T*(K.val*branch π s*(R.rep d.1).val)) _
  rw [←mul_assoc T, mul_assoc K.val, ←mul_assoc T]
  exact h (T*K.val) u

omit [Fintype (ClassGroup A)] [CharZero A] in
theorem Align.point (h : Align D π R d d' s) :
    D.genuine π R d'=D.marked π (branch π s*(R.rep d.1).val) d.2 := by
  have hc := h 1 1
  simp only [one_mul] at hc
  rw [D.clean_eq π (R.hN _)] at hc
  exact hc

omit [Fintype (ClassGroup A)] [CharZero A] in
theorem Align.twin {D : Fibre e o (n+1)} {d d' : Disk A (n+1)}
    (h : Align D π R d d' s) :
    D.genuine π R (QSeries.Jet.twin n d') =
      D.marked π (branch π s*(R.rep d.1).val) (flip (n+1)*d.2) := by
  have hc := h 1 (flip (n+1))
  simp only [one_mul] at hc
  rw [D.clean_eq π (R.hN _)] at hc
  exact hc

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.normalize_all
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.translate_all
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Align.extend
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Align.twin
end