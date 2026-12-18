import ReceiverWeierstrass
import ReceiverTateCycle
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.RingTheory.Ideal.Nonunits

/-! Horizontal Landen propagation, without q-expansion comparison.
The source and target use the actual lattices and actual half-periods.
A closed nonbacktracking 2-isogeny circuit forces algebraicity over
the rationals, by a unit argument in the integral closure. -/
noncomputable section
namespace DotsCurve.Center.Receiver.WP
open PeriodPair Algebra
open scoped Classical

structure Mark (L : PeriodPair) (a b : ℂ) : Prop where
  na : a ∉ L.lattice
  ta : a+a ∈ L.lattice
  nb : b ∉ L.lattice
  tb : b+b ∈ L.lattice
  sep : b-a ∉ L.lattice

structure Cover (L M : PeriodPair) (c a : ℂ) : Prop where
  nc : c ≠ 0
  na : a ∉ L.lattice
  ta : a+a ∈ L.lattice
  pre : ∀ z : ℂ, c*z ∈ M.lattice ↔ z ∈ L.lattice ∨ z-a ∈ L.lattice

variable {L M : PeriodPair} {a b c z d : ℂ}

theorem Mark.ba (h : Mark L a b) : ℘[L] b ≠ ℘[L] a := by
  rw [ne_eq,nequiv L h.nb h.na]
  rintro (he|he)
  · exact h.sep he
  · apply h.sep
    rw [show b-a=b+a-(a+a) by ring]
    exact sub_mem he h.ta

theorem Mark.nc (h : Mark L a b) : a+b ∉ L.lattice :=
  fun he => h.ba ((nequiv L h.nb h.na).mpr (.inr (by rwa [add_comm])))

theorem Mark.tc (h : Mark L a b) : a+b+(a+b) ∈ L.lattice := by
  rw [show a+b+(a+b)=a+a+(b+b) by ring]
  exact add_mem h.ta h.tb

theorem Mark.ac (h : Mark L a b) : ℘[L] (a+b) ≠ ℘[L] a := by
  apply Mark.ba (L:=L)
  exact ⟨h.na,h.ta,h.nc,h.tc,by simpa using h.nb⟩

theorem Mark.bc (h : Mark L a b) : ℘[L] b ≠ ℘[L] (a+b) := by
  apply Ne.symm
  apply Mark.ba (L:=L)
  exact ⟨h.nb,h.tb,h.nc,h.tc,by simpa using h.na⟩

theorem Mark.lam_x (h : Mark L a b) : lam L a b = x L a b (a+b) :=
  lam_eq L h.na h.ta h.nb h.tb h.nc h.tc h.ba h.ac h.bc

theorem Mark.nz (h : Mark L a b) : lam L a b ≠ 0 := by
  rw [h.lam_x,x]
  exact div_ne_zero (sub_ne_zero.mpr h.ac) (sub_ne_zero.mpr h.ba)

theorem Mark.no (h : Mark L a b) : lam L a b ≠ 1 := by
  rw [h.lam_x,x,ne_eq,div_eq_iff (sub_ne_zero.mpr h.ba),one_mul,sub_left_inj]
  exact h.bc.symm

theorem sum_scale (hc : c ≠ 0) (u t : ℂ) :
    c^2*(1/(c*u-c*t)^2-1/(c*t)^2) = 1/(u-t)^2-1/t^2 := by
  have hh (y : ℂ) : c^2*(1/(c*y)^2)=1/y^2 := by
    rw [mul_pow,one_div,mul_inv,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hc),one_mul,one_div]
  rw [← mul_sub,mul_sub,hh,hh]

theorem similarP (hc : c ≠ 0) (h : ∀ t : ℂ, c*t ∈ M.lattice ↔ t ∈ L.lattice)
    (u : ℂ) : c^2*℘[M] (c*u) = ℘[L] u := by
  let e : L.lattice ≃ M.lattice :=
    { toFun := fun t => ⟨c*t,(h t).mpr t.property⟩
      invFun := fun s => ⟨s.val/c,(h _).mp (by rw [mul_div_cancel₀ _ hc];exact s.property)⟩
      left_inv := fun t => Subtype.ext (mul_div_cancel_left₀ _ hc)
      right_inv := fun s => Subtype.ext (mul_div_cancel₀ _ hc) }
  refine (e.hasSum_iff.mpr ((M.hasSum_weierstrassP (c*u)).mul_left (c^2))).unique ?_
  exact (L.hasSum_weierstrassP u).congr_fun (fun t => sum_scale hc u t)

theorem similar_lam (hc : c ≠ 0) (h : ∀ t : ℂ, c*t ∈ M.lattice ↔ t ∈ L.lattice)
    (m : Mark L a b) (m' : Mark M (c*a) (c*b)) : lam M (c*a) (c*b) = lam L a b := by
  rw [m.lam_x,m'.lam_x,← mul_add,x,x,← similarP hc h a,← similarP hc h b,
    ← similarP hc h (a+b),← mul_sub,← mul_sub,mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

def Cover.idx (h : Cover L M c a) : (L.lattice ⊕ L.lattice) → M.lattice :=
  Sum.elim (fun t => ⟨c*t,(h.pre t).mpr (.inl t.property)⟩)
    (fun t => ⟨c*(t.val+a),(h.pre _).mpr (.inr (by simp))⟩)

theorem Cover.bij (h : Cover L M c a) : Function.Bijective h.idx := by
  have neq (r s : L.lattice) : c*r.val ≠ c*(s.val+a) := by
    intro he
    apply h.na
    have ht : a=r.val-s.val := by rw [mul_left_cancel₀ h.nc he];ring
    rw [ht]
    exact sub_mem r.property s.property
  constructor
  · rintro (r|r) (s|s) he
    · exact congrArg Sum.inl (Subtype.ext (mul_left_cancel₀ h.nc (Subtype.ext_iff.mp he)))
    · exact False.elim (neq r s (Subtype.ext_iff.mp he))
    · exact False.elim (neq s r (Subtype.ext_iff.mp he.symm))
    · exact congrArg Sum.inr (Subtype.ext
        (add_right_cancel (mul_left_cancel₀ h.nc (Subtype.ext_iff.mp he))))
  · intro s
    have hc : c*(s.val/c)=s.val := mul_div_cancel₀ _ h.nc
    rcases (h.pre (s.val/c)).mp (by rw [hc];exact s.property) with hl|hl
    · exact ⟨.inl ⟨_,hl⟩,Subtype.ext hc⟩
    · refine ⟨.inr ⟨_,hl⟩,Subtype.ext ?_⟩
      change c*(s.val/c-a+a)=s.val
      rwa [sub_add_cancel]

theorem Cover.sumP (h : Cover L M c a) (u : ℂ) :
    c^2*℘[M] (c*u) = ℘[L] u + (℘[L] (u-a) - ℘[L] a) := by
  let e := Equiv.ofBijective h.idx h.bij
  refine (e.hasSum_iff.mpr ((M.hasSum_weierstrassP (c*u)).mul_left (c^2))).unique ?_
  apply HasSum.sum
  · exact (L.hasSum_weierstrassP u).congr_fun (fun t => sum_scale h.nc u t)
  · rw [← L.weierstrassP_neg a]
    refine ((L.hasSum_weierstrassP (u-a)).sub (L.hasSum_weierstrassP (-a))).congr_fun ?_
    intro t
    change c^2*(1/(c*u-c*(t.val+a))^2-1/(c*(t.val+a))^2)=
      1/(u-a-t.val)^2-1/(t.val)^2-(1/(-a-t.val)^2-1/(t.val)^2)
    rw [sum_scale h.nc,show u-(t.val+a)=u-a-t.val by ring,
      show -a-t.val=-(t.val+a) by ring,neg_sq,sub_sub_sub_cancel_right]

theorem shift_two (m : Mark L a b) {t : ℂ} (ht : t∉L.lattice) (he : ℘[L] t≠℘[L] a) :
    (℘[L] (t-a)-℘[L] a)*(℘[L] t-℘[L] a)=3*(℘[L] a)^2-L.g₂/4 := by
  have hs : ℘[L] (t-a)=℘[L] (t+a) := by
    apply eq_of_period
    rw [show t-a-(t+a)=-(a+a) by ring]
    exact neg_mem m.ta
  rw [hs,addx L ht m.na he,zero_two L m.ta,sub_zero,div_pow,tr_cubic L m.na m.ta ht]
  have hn := sub_ne_zero.mpr he
  field_simp
  ring

theorem Mark.quad (m : Mark L a b) :
    (℘[L] b-℘[L] a)^2+3*℘[L] a*(℘[L] b-℘[L] a)+(3*℘[L] a^2-L.g₂/4)=0 := by
  have eh := tr_cubic L m.na m.ta m.nb
  rw [zero_two L m.tb,zero_pow (by decide : 2≠0)] at eh
  exact (mul_eq_zero.mp eh.symm).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr m.ba))

theorem Cover.dualP (h : Cover L M c a) (m : Mark L a b) : c^2*℘[M] (c*b) = -2*℘[L] a := by
  rw [h.sumP]
  apply mul_right_cancel₀ (sub_ne_zero.mpr m.ba)
  linear_combination m.quad + shift_two m m.nb m.ba

theorem Cover.liftP (h : Cover L M c a) (m : Mark L a b)
    (hn : c*z ∉ M.lattice) (ht : c*z + c*z ∈ M.lattice)
    (he : ℘[M] (c*b)≠℘[M] (c*z)) :
    c^2*℘[M] (c*z)=℘[L] a+2*(℘[L] z-℘[L] a) ∧
    (℘[L] z-℘[L] a)^2 = 3*(℘[L] a)^2-L.g₂/4 := by
  have hz : z∉L.lattice := fun hh => hn ((h.pre _).mpr (.inl hh))
  have hza : z-a∉L.lattice := fun hh => hn ((h.pre _).mpr (.inr hh))
  have hu : z+z-a∈L.lattice := by
    rw [← mul_add,h.pre] at ht
    rcases ht with ht|ht
    · exact False.elim (he (mul_left_cancel₀ (pow_ne_zero 2 h.nc)
        ((h.dualP m).trans (h.dualP ⟨m.na,m.ta,hz,ht,hza⟩).symm)))
    · exact ht
  have hu' : ℘[L] (z-a)=℘[L] z :=
    (nequiv L hza hz).mpr (.inr (by rwa [show z-a+z=z+z-a by ring]))
  constructor
  · rw [h.sumP,hu'];ring
  · have he' : ℘[L] z ≠ ℘[L] a := by
      rw [ne_eq,nequiv L hz m.na]
      rintro (hh|hh)
      · exact hza hh
      · exact hza (by rw [show z-a=z+a-(a+a) by ring];exact sub_mem hh m.ta)
    have hf := shift_two m hz he'
    rw [hu',← sq (℘[L] z-℘[L] a)] at hf
    exact hf

theorem lande {A Y U q : ℂ} (hy : Y≠0) (hd : 3*A+2*U ≠0)
    (hq : Y^2+3*A*Y+q=0) (hu : U^2=q) :
    (4*U/(3*A+2*U))^2*(1-q/Y^2)^2=16*(q/Y^2)*(1-4*U/(3*A+2*U)) := by
  rw [←hu] at hq ⊢
  have hi : (1-U^2/Y^2)^2 = (3*A+2*U)*(3*A-2*U)/Y^2 := by
    rw [show 1-U^2/Y^2=(Y^2-U^2)/Y^2 by field_simp <;> ring]
    rw [div_pow,div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hy)) (pow_ne_zero 2 hy)]
    linear_combination Y^2*(Y^2-3*A*Y+U^2)*hq
  rw [hi,show 3*A-2*U=3*A+2*U-4*U by ring]
  generalize 3*A+2*U=w at hd ⊢
  field_simp
  <;> ring

theorem Cover.step (h : Cover L M c a) (m : Mark L a b)
    (m' : Mark M d (c*b)) : (lam M d (c*b))^2*(1-lam L a b)^2 =
    16*lam L a b*(1-lam M d (c*b)) := by
  let u := d/c
  let v := u+b
  have hu : c*u=d := mul_div_cancel₀ _ h.nc
  have hv : c*v=d+c*b := by rw [show v=u+b from rfl,mul_add,hu]
  obtain ⟨h₁,h₂⟩ := h.liftP (z:=u) m (by rw [hu];exact m'.na)
    (by rw [hu];exact m'.ta) (by rw [hu];exact m'.ba)
  obtain ⟨h₃,h₄⟩ := h.liftP (z:=v) m (by rw [hv];exact m'.nc)
    (by rw [hv];exact m'.tc) (by rw [hv];exact m'.bc)
  rw [hu] at h₁
  rw [hv] at h₃
  have he : ℘[L] v-℘[L] a= -(℘[L] u-℘[L] a) := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp (h₄.trans h₂.symm)).resolve_left ?_
    intro hh
    apply m'.ac
    apply mul_left_cancel₀ (pow_ne_zero 2 h.nc)
    rw [h₁,h₃,hh]
  rw [he] at h₃
  have hb := h.dualP m
  let U := ℘[L] u-℘[L] a
  have hd : 3*℘[L] a+2*U≠0 := by
    have ht := mul_ne_zero (pow_ne_zero 2 h.nc) (sub_ne_zero.mpr m'.ba.symm)
    rw [mul_sub,h₁,hb] at ht
    rw [show 3*℘[L] a+2*U= ℘[L] a+2*(℘[L] u-℘[L] a) - -2*℘[L] a by unfold U;ring]
    exact ht
  have hk : lam M d (c*b) = 4*U/(3*℘[L] a+2*U) := by
    rw [m'.lam_x,x,←mul_div_mul_left _ _ (pow_ne_zero 2 h.nc),mul_sub,mul_sub,h₃,h₁,hb]
    change (℘[L] a+2*(-U)-(℘[L] a+2*U))/(-2*℘[L] a-(℘[L] a+2*U))=_
    rw [show ℘[L] a+2*(-U)-(℘[L] a+2*U)=-(4*U) by ring,
      show -2*℘[L] a-(℘[L] a+2*U)=-(3*℘[L] a+2*U) by ring,neg_div_neg_eq]
  rw [hk]
  exact lande (sub_ne_zero.mpr m.ba) hd m.quad h₂

def tr (z : ℂ) := z/(1-z)
def Link (u v : ℂ) := v^2=u*(16*(1+u)*(1+v))

theorem Cover.link (h : Cover L M c a) (m : Mark L a b)
    (m' : Mark M d (c*b)) : Link (tr (lam L a b)) (tr (lam M d (c*b))) := by
  have h₁ := sub_ne_zero.mpr m.no.symm
  have h₂ := sub_ne_zero.mpr m'.no.symm
  have he := h.step m m'
  unfold Link tr
  rw [show 1+lam L a b/(1-lam L a b)=1/(1-lam L a b) by field_simp ; ring,
    show 1+lam M d (c*b)/(1-lam M d (c*b))=1/(1-lam M d (c*b)) by field_simp ; ring]
  field_simp
  linear_combination he

theorem Link.integral {u v : ℂ} (h : Link u v) (R : Type) [CommRing R]
    [Algebra R ℂ] (hu : IsIntegral R u) : IsIntegral R v := by
  have hi : IsIntegral R (8*u*(1+u)) :=
    ((isIntegral_natCast 8).mul hu).mul ((show IsIntegral R (1:ℂ) from isIntegral_one).add hu)
  have hv : IsIntegral R ((v-8*u*(1+u))^2) := by
    rw [show (v-8*u*(1+u))^2=(8*u*(1+u))^2+2*(8*u*(1+u)) by
      unfold Link at h;linear_combination h]
    exact (hi.pow 2).add ((isIntegral_natCast 2).mul hi)
  simpa only [sub_add_cancel] using (IsIntegral.of_pow (by decide : 0<2) hv).add hi

theorem link_unit (A : Type) [CommRing A] [IsDomain A] (ι : ℚ →+* A) (f : ℕ → A)
    (h : ∀ i, f (i+1)^2=f i*(16*(1+f i)*(1+f (i+1))))
    {d : ℕ} (hd : 0<d) (hp : f d=f 0) (hn : f 0≠0) : IsUnit (f 0) := by
  by_contra hbad
  obtain ⟨I,hI,h₀⟩ := exists_max_ideal_of_mem_nonunits (a:=f 0) hbad
  have hi := hI.isPrime
  let : I.IsPrime := hi
  have ha (n : ℕ) : f n ∈ I := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      apply hi.mem_of_pow_mem 2
      rw [h n]
      exact I.mul_mem_right _ ih
  have hb (n : ℕ) : 1+f n ∉ I := fun hh =>
    hi.one_notMem (by simpa only [add_sub_cancel_right] using I.sub_mem hh (ha n))
  have hc : (16:A) ∉ I := I.notMem_of_isUnit (by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (16:ℚ)≠0)).map ι)
  have hf (n : ℕ) : ∃ b : A, b∉I ∧ f n^(2^n)=f 0*b := by
    induction n with
    | zero => exact ⟨1,hi.one_notMem,by simp⟩
    | succ n ih =>
      obtain ⟨b,hb',he⟩ := ih
      refine ⟨b*(16*(1+f n)*(1+f (n+1)))^(2^n),?_,?_⟩
      · intro hh
        have hx := hi.mem_of_pow_mem _ ((hi.mem_or_mem hh).resolve_left hb')
        exact hc ((hi.mem_or_mem ((hi.mem_or_mem hx).resolve_right (hb (n+1)))).resolve_right (hb n))
      · rw [pow_succ',pow_mul,h,mul_pow,he,mul_assoc]
  obtain ⟨b,hb',he⟩ := hf d
  have h2 : (1:ℕ) < 2^d := one_lt_pow₀ (by norm_num) hd.ne'
  have hk : 2^d=2^d-1+1 := by omega
  rw [hp,hk,pow_succ'] at he
  apply hb'
  rw [← mul_left_cancel₀ hn he]
  exact I.pow_mem_of_mem h₀ _ (by omega)

theorem link_cycle (f : ℕ → ℂ) (h : ∀ i, Link (f i) (f (i+1)))
    {d : ℕ} (hd : 0<d) (hp : f d=f 0) (hn : f 0≠0) : IsIntegral ℚ (f 0) := by
  let R := ℚ[f 0]
  have hi (n : ℕ) : IsIntegral R (f n) := by
    induction n with
    | zero =>
      exact isIntegral_algebraMap (x := (⟨f 0,Algebra.subset_adjoin (Set.mem_singleton _)⟩ : R))
    | succ n ih => exact (h n).integral R ih
  let A := integralClosure R ℂ
  let a : ℕ→A := fun n => ⟨f n,hi n⟩
  have h₁ : ∀ i, a (i+1)^2=a i*(16*(1+a i)*(1+a (i+1))) := fun i =>
    Subtype.ext (h i)
  have hu := link_unit A ((algebraMap R A).comp (algebraMap ℚ R)) a h₁ hd (Subtype.ext hp) (fun he =>
    hn (congrArg (fun z : A => z.val) he))
  obtain ⟨y,hy⟩ := hu.exists_right_inv
  have he : f 0*y.val=1 := congrArg (fun z : A => z.val) hy
  apply CM.Tate.integral_of_inverse hn
  rw [inv_eq_of_mul_eq_one_right he]
  exact y.property

theorem cycle_lam {f : ℕ → ℂ} (h : ∀ i, Link (tr (f i)) (tr (f (i+1))))
    {d : ℕ} (hd : 0<d) (hp : f d=f 0) (hn : f 0≠0) (ho : f 0≠1) :
    IsIntegral ℚ (f 0) := by
  have he := link_cycle (fun i => tr (f i)) h hd (congrArg tr hp)
    (div_ne_zero hn (sub_ne_zero.mpr ho.symm))
  have ha : 1+tr (f 0)≠0 := by
    have hk := sub_ne_zero.mpr ho.symm
    rw [tr, show 1+f 0/(1-f 0)=1/(1-f 0) by field_simp ; ring]
    exact div_ne_zero one_ne_zero hk
  have hb : f 0=tr (f 0) / (1+tr (f 0)) := by
    rw [eq_div_iff ha]
    unfold tr
    have hk := sub_ne_zero.mpr ho.symm
    field_simp
    ring
  rw [hb,div_eq_mul_inv]
  exact he.mul ((show IsIntegral ℚ (1:ℂ) from isIntegral_one).add he).inv

#print axioms DotsCurve.Center.Receiver.WP.Cover.link
#print axioms DotsCurve.Center.Receiver.WP.cycle_lam
end DotsCurve.Center.Receiver.WP
