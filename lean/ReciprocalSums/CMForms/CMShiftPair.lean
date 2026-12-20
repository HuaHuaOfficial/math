import ReciprocalSums.CMForms.CMActual
import ReciprocalSums.CMForms.CMGeneratorBundle
import ReciprocalSums.CMForms.CMDetector

/-! All representatives on a disk use a single lift and a
single modulus, not a different principal multiplier at each vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open Tate Velu Return Return.Landing ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Good WeierstrassCurve
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

variable {A:Type} [CommRing A] {p N n q k:ℕ} {f:Form p N}
   {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
   {I J:Ideal A} {L:PeriodPair} {a b:ℂ} {ιc:AA→+*ℂ} {m:ℚ} {c:A}
   {h:Principal o L} {B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b}
   {g:GI} {R:Motion h B (ιc.comp g.toRingHom)}

theorem move_value (M : Model) (m : ℚ) {P Q : PairClass}
    (hg : g.toRingHom ∘ liftJ ιc P=liftJ ιc Q) :
    act m g (read ιc M m P)=read ιc M m Q := by
  by_cases hv : (leg (ι ℚ m)).Nonsingular (coords M (liftJ ιc P))
  · have he := (project_map g.toRingHom (g.commutes m) hv).2
    rw [coords_map,hg] at he
    exact he.symm
  have hu : ¬(leg (ι ℚ m)).Nonsingular (coords M (liftJ ιc Q)) := by
    intro hs
    have he := (project_map g.symm.toRingHom (g.symm.commutes m) hs).1
    have hr : g.symm.toRingHom ∘ liftJ ιc Q=liftJ ιc P := by
      rw [←hg];funext i;exact g.symm_apply_apply _
    rw [coords_map,hr] at he
    exact hv he
  rw [read,read,toPoint,toPoint,Projective.Point.toAffine_of_singular hv,
    Projective.Point.toAffine_of_singular hu]
  rfl

theorem move_cusp [Fact p.Prime] (T:R.Factor k) (r:R.PlaceAt J)
    (hc:o.i c=r.scale*T.c) (u w:U n)
    (D:Fibre e o n) (gen:Generator J k c)
    (hk:2^(n+2)∣k) (hi:(k:A)∈I) (hl:IsUnit (D.l c))
    (hw:D.l c=(w:ZMod (2^(n+2)))*D.r c) :
    g (Function.invFun ιc ((cusp ((D.orbit I u).map o.i.toAddMonoidHom))⁻¹))=
      Function.invFun ιc ((cusp ((D.orbit (J*I) (w*u)).map o.i.toAddMonoidHom))⁻¹) := by
  have hH (x:A) : (k:A)*x∈D.orbit I u := by
    apply (D.mem_left _ _).mpr
    refine ⟨I.mul_mem_right x hi,?_⟩
    have h₀ : (k:ZMod (2^(n+2)))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk
    simp only [map_mul,map_natCast,h₀,zero_mul,mul_zero]
  obtain ⟨x,hx,he⟩ := transport_ideal T r hc hH (gen.orbit D hk hl hw hi u)
  change ιc (g x)=_ at he
  rw [←hx,←he,Function.leftInverse_invFun ιc.injective x,
    Function.leftInverse_invFun ιc.injective (g x)]

variable [IsDedekindDomain A] [Fintype (ClassGroup A)]

theorem same_modulus [NeZero N] [Ring.HasFiniteQuotients A] (π:A→+*ZMod N)
    (S:Reps A N q) (n:ℕ) :
    ∃k:ℕ,0<k ∧ 2^(n+2)∣k ∧ ∀i:ClassGroup A,
      (k:A)∈(S.rep i).val ∧ (k:A)∈(S.rep i).val*RingHom.ker π := by
  let v : ClassGroup A → ℕ := fun i => Ideal.absNorm (S.rep i).val
  let r := ∏ i,v i
  have hr : 0<r := Finset.prod_pos fun i _ => Ideal.absNorm_pos_of_nonZeroDivisors (S.rep i)
  refine ⟨2^(n+2)*(r*N),by have := NeZero.pos N;positivity,dvd_mul_right _ _,?_⟩
  intro i
  obtain ⟨t,ht⟩ : v i ∣ r := Finset.dvd_prod_of_mem v (Finset.mem_univ _)
  have hi : (r:A)∈(S.rep i).val := by
    rw [ht,Nat.cast_mul]
    exact (S.rep i).val.mul_mem_right _ (Ideal.absNorm_mem _)
  have hn : (N:A)∈RingHom.ker π := by
    change π (N:A)=0
    rw [map_natCast,ZMod.natCast_self]
  rw [Nat.cast_mul,Nat.cast_mul]
  exact ⟨(S.rep i).val.mul_mem_left _ ((S.rep i).val.mul_mem_right _ hi),
    ((S.rep i).val*RingHom.ker π).mul_mem_left _ (Ideal.mul_mem_mul hi hn)⟩

variable [NeZero N] [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem move_disk (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (n:ℕ)
    (P:Reps A N q) (hd:2∣N) (g:cutGroup χ) :
    ∃ j:ClassGroup A,∃ c:A,∀ t≤n,∀D:Fibre e o t,
      ∃ w:U t,D.l c=(w:ZMod (2^(t+2)))*D.r c ∧ IsUnit (D.r c) ∧
      ∀ d:Disk A t,g.val.toRingHom ∘ liftJ ιc (D.genuine π P d) =
        liftJ ιc (D.marked π ((P.rep j).val*(P.rep d.1).val) (w*d.2)) := by
  obtain ⟨L,a,b,h,⟨B⟩⟩ := principal_frame o S ho ιc
  have hp : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨R⟩ := motion h B hp hχ g
  obtain ⟨j,⟨r⟩⟩ := R.normalize_at P
  obtain ⟨k,hk,hk',hi⟩ := same_modulus π P n
  obtain ⟨T⟩ := R.factor hk
  obtain ⟨c,hc,gen⟩ := r.generator T
  refine ⟨j,c,?_⟩
  intro t ht D
  have hv : 2^(t+2)∣k := dvd_trans (pow_dvd_pow 2 (Nat.add_le_add_right ht _)) hk'
  obtain ⟨w,hl,hw⟩ := gen.axes D ((P.hN j).smaller hd) hv
  have hr : IsUnit (D.r c) := by
    rw [hw] at hl
    exact isUnit_of_mul_isUnit_right hl
  refine ⟨w,hw,hr,?_⟩
  rintro ⟨i,u⟩
  change g.val.toRingHom ∘ liftJ ιc (point π o (D.orbit (P.rep i).val u)) =
    liftJ ιc (D.marked π ((P.rep j).val*(P.rep i).val) (w*u))
  rw [←D.clean_eq π (P.hN i) u]
  have h₁ := move_cusp T r hc u w D gen hv (hi i).1 hl hw
  have h₂ := move_cusp T r hc u w D gen hv (hi i).2 hl hw
  rw [←mul_assoc] at h₂
  funext s
  fin_cases s
  · exact h₁
  exact h₂

/-- One parameter in the 2-adic integers produces the simultaneous
shifts at every level at most n. No choice of an Artin map is used. -/
theorem move_all (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (n:ℕ)
    (P:Reps A N q) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hodd:Odd (Fintype.card (ClassGroup A))) {a:ClassGroup A→ℤ_[2]}
    (ha:Labels (e:=e) (o:=o) P a) (g:cutGroup χ) :
    ∃ j:ClassGroup A,∃ b:ℤ_[2],∀ t≤n,∀D:Fibre e o t,∃τ:Equiv.Perm (Disk A t),
      ∀ d:Disk A t,(τ d).1=j*d.1 ∧ coord a (τ d)=coord a d + red t b ∧
        g.val.toRingHom ∘ liftJ ιc (D.genuine π P d) =liftJ ιc (D.genuine π P (τ d)) ∧
        ∀ M:Model,∀m:ℚ, act m g.val (read ιc M m (D.genuine π P d))=
          read ιc M m (D.genuine π P (τ d)) := by
  obtain ⟨j,c,hc⟩ := move_disk (e:=e) o S ho hχ ιc n P hd g
  obtain ⟨D₀⟩ := fibre_exists o e hd n
  obtain ⟨w₀,hw₀,hr₀,_⟩ := hc n le_rfl D₀
  obtain ⟨b,hb,_⟩ := D₀.principal_digit hw₀ hr₀
  refine ⟨j,a j-b,?_⟩
  intro t ht D
  obtain ⟨w,hw,hr,hh⟩ := hc t ht D
  obtain ⟨b',hb',he'⟩ := D.principal_digit hw hr
  have he : red t b=Dyadic.digit t w := by rw [hb.unique hb' hu,he']
  have hj := (P.hN j).smaller hd
  obtain ⟨σ,hσ,hh'⟩ := D.permute π P (J:=P.rep j) hu hd hodd hj (ha j)
  let r : Equiv.Perm (Disk A t) := Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft w)
  refine ⟨r.trans σ,?_⟩
  intro d
  have eq : D.genuine π P (σ (r d)) =
      D.marked π ((P.rep j).val*(P.rep d.1).val) (w*d.2) := by
    rw [(hσ (r d)).1,D.transform_eq π (P.hN _) hj]
    rfl
  have hm : g.val.toRingHom ∘ liftJ ιc (D.genuine π P d) =
      liftJ ιc (D.genuine π P (σ (r d))) := by rw [eq,hh]
  refine ⟨?_,?_,hm,fun M m => move_value M m hm⟩
  · exact (hh' (r d)).trans (by rw [P.at_class];rfl)
  change coord a (σ (r d))=_
  rw [translated D π P ha hd hu hσ]
  change red t (a d.1) - Dyadic.digit t (w*d.2) + red t (a j) =
    red t (a d.1) - Dyadic.digit t d.2 + red t (a j-b)
  rw [Dyadic.digit_mul,map_sub,he]
  abel

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end

/-! The first j-invariant of the true CM point determines
the intrinsic dyadic label, including elliptic fixed points.  For use
without any nonzero character sum. The six-mark calculation below
reuses the private computational lemmas in this new namespace. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open Tate Velu Return Return.Landing ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative PeriodPair
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

namespace Distinguish
private def MarkedBy (L : PeriodPair) (x : ℂ) : Prop :=
  ∃ a b : ℂ, WP.Mark L a b ∧ WP.lam L a b = x

private theorem labels_sub {L : PeriodPair} {x : ℂ} (h : MarkedBy L x) : MarkedBy L (1-x) := by
  obtain ⟨a,b,m,rfl⟩ := h
  have m' : WP.Mark L b a := ⟨m.nb,m.tb,m.na,m.ta,
    fun hh => m.sep (by simpa only [neg_sub] using neg_mem hh)⟩
  refine ⟨b,a,m',?_⟩
  rw [m'.lam_x,m.lam_x,add_comm b a,WP.x,WP.x]
  have h₁ := sub_ne_zero.mpr m.ba
  have h₂ := sub_ne_zero.mpr m'.ba
  field_simp
  ring

private theorem labels_inv {L : PeriodPair} {x : ℂ} (h : MarkedBy L x) : MarkedBy L x⁻¹ := by
  obtain ⟨a,b,m,rfl⟩ := h
  have m' : WP.Mark L a (a+b) := ⟨m.na,m.ta,m.nc,m.tc,by simpa using m.nb⟩
  have hp : ℘[L] (a+(a+b)) = ℘[L] b := WP.eq_of_period L (by
    rw [show a+(a+b)-b=a+a by ring]
    exact m.ta)
  refine ⟨a,a+b,m',?_⟩
  rw [m'.lam_x,m.lam_x,WP.x,WP.x,hp,inv_div]

private def legJ (x : ℂ) := (16*(1-x+x^2))^3 / (16*x^2*(1-x)^2)

private lemma read_pair {L : PeriodPair} {x y : ℂ} (h : MarkedBy L x) (hx : x ≠ 0)
    (he : (x*y-1)*(x*(1-y)-1) = 0) : MarkedBy L y := by
  have hu {w : ℂ} (e : x*w-1=0) : w=x⁻¹ :=
    ((eq_div_iff hx).mpr ((mul_comm w x).trans (sub_eq_zero.mp e))).trans (one_div x)
  rcases mul_eq_zero.mp he with e|e
  · rw [hu e]
    exact labels_inv h
  · have es : y=1-x⁻¹ := by rw [←hu e,sub_sub_cancel]
    rw [es]
    exact labels_sub (labels_inv h)

private theorem read_legJ {L : PeriodPair} {a b y : ℂ}
    (m : WP.Mark L a b) (hy : y ≠ 0) (hy' : y ≠ 1)
    (he : legJ (WP.lam L a b) = legJ y) : MarkedBy L y := by
  let x := WP.lam L a b
  have nx : x ≠ 0 := m.nz
  have n1 : 1-x ≠ 0 := sub_ne_zero.mpr m.no.symm
  have n2 : 1-y ≠ 0 := sub_ne_zero.mpr hy'.symm
  have dx : 16*x^2*(1-x)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nx)) (pow_ne_zero _ n1)
  have dy : 16*y^2*(1-y)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) (pow_ne_zero _ n2)
  change legJ x = legJ y at he
  unfold legJ at he
  have eq := (div_eq_div_iff dx dy).mp he
  have fac : ((y-x)*(y-(1-x))) * (((x*y-1)*(x*(1-y)-1)) *
      (((1-x)*y-1)*((1-x)*(1-y)-1))) = 0 := by
    linear_combination -(1/65536 : ℂ) * eq
  have hx : MarkedBy L x := ⟨a,b,m,rfl⟩
  rcases mul_eq_zero.mp fac with e|e
  · rcases mul_eq_zero.mp e with e|e
    · rw [sub_eq_zero.mp e]; exact hx
    · rw [sub_eq_zero.mp e]; exact labels_sub hx
  · rcases mul_eq_zero.mp e with e|e
    · exact read_pair hx nx e
    · exact read_pair (labels_sub hx) n1 e

theorem cusp_equal (L M:PeriodPair)
    (h:cusp L.lattice.toAddSubgroup=cusp M.lattice.toAddSubgroup) :
    ∃ u:ℂ,u≠0 ∧ scale u L.lattice.toAddSubgroup=M.lattice.toAddSubgroup := by
  have m := WP.standard M
  have e := congrArg (fun x:ℂ => x⁻¹) ((presented (WP.standard L)
    (WD.nonzero_period L)).symm.trans (h.trans (presented m (WD.nonzero_period M))))
  simp only [inv_div] at e
  obtain ⟨a,b,d,hd⟩ := read_legJ (WP.standard L) m.nz m.no e
  have hl : ℘[L] b-℘[L] a ≠ 0 := sub_ne_zero.mpr d.ba
  have hm : ℘[M] (M.ω₂/2)-℘[M] (M.ω₁/2) ≠ 0 := sub_ne_zero.mpr m.ba
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq
    ((℘[L] b-℘[L] a)/(℘[M] (M.ω₂/2)-℘[M] (M.ω₁/2))) (show 0<2 by decide)
  have hn : u≠0 := by
    intro hz
    exact div_ne_zero hl hm (by rw [←hu,hz];norm_num)
  have hv := (Rigid.scaled d m hn hd ((eq_div_iff hm).mp hu).symm).1
  refine ⟨u,hn,?_⟩
  apply AddSubgroup.ext
  intro z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (hv _).mpr hw
  intro hz
  exact ⟨z/u,(hv _).mp (by rwa [mul_div_cancel₀ _ hn]),mul_div_cancel₀ _ hn⟩

variable {A:Type} [CommRing A] {p N n q k:ℕ} [Fact p.Prime] {f:Form p N}
   {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
   {I J:Ideal A} {L:PeriodPair} {a b:ℂ} {ιc:AA→+*ℂ}

theorem chart_subgroup (o:Oriented A f) (H:AddSubgroup A)
    (hk:0<k) (hh:∀x:A,(k:A)*x∈H) :
    ∃M:PeriodPair,M.lattice.toAddSubgroup=H.map o.i.toAddMonoidHom := by
  obtain ⟨M,hM⟩ := Lambda.period o (T:=H) (n:=(k:ℤ)) (by exact_mod_cast hk)
    (by simpa only [Int.cast_natCast,mul_one] using hh 1)
    (by simpa only [Int.cast_natCast] using hh o.root)
  exact ⟨M,AddSubgroup.ext hM⟩

theorem orbit_chart (D:Fibre e o n) (I:Ideal A) (u:U n)
    (hk:0<k) (hm:(k:A)∈I) :
    ∃M:PeriodPair,M.lattice.toAddSubgroup=(D.orbit I u).map o.i.toAddMonoidHom := by
  apply chart_subgroup o _ (k:=2^(n+2)*k) (by positivity)
  intro x
  rw [Nat.cast_mul,mul_assoc]
  exact D.conductor_mem (I.mul_mem_right _ hm) u

variable [IsDedekindDomain A] [Fintype (ClassGroup A)]
   [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
   [Module.Finite ℤ A]

/-- ReceiverHull.point_fraction and ReceiverLabels.intrinsic use
only the second lattice.  Here we isolate that exact argument. -/
private theorem from_scale (o:Oriented A f) {L M:AddSubgroup A}
    (hn:∃x∈L,x≠0) {u:ℂ} (hu:u≠0)
    (he:scale u (L.map o.i.toAddMonoidHom)=M.map o.i.toAddMonoidHom) :
    ∃a b:A,a≠0 ∧ b≠0 ∧ scale a L=scale b M := by
  obtain ⟨b,hb,hb'⟩ := hn
  have hb₀ : o.i b ≠ 0 := fun h' => hb' (o.inj (h'.trans (map_zero _).symm))
  have ha : u * o.i b ∈ M.map o.i.toAddMonoidHom := by
    rw [← he]
    exact ⟨o.i b,⟨b,hb,rfl⟩,rfl⟩
  obtain ⟨a,ha,ha'⟩ := ha
  change o.i a = u * o.i b at ha'
  refine ⟨a,b,fun e => (mul_ne_zero hu hb₀) (by rw [← ha',e,map_zero]),hb',?_⟩
  have hh : (scale a L).map o.i.toAddMonoidHom =
      (scale b M).map o.i.toAddMonoidHom := by
    rw [← scale_image,← scale_image,← he,scale_mul,ha',mul_comm u]
  ext z
  constructor
  · intro hz
    have hm : o.i z ∈ (scale b M).map o.i.toAddMonoidHom := by
      rw [← hh];exact ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hw'⟩ := hm
    exact o.inj hw' ▸ hw
  intro hz
  have hm : o.i z ∈ (scale a L).map o.i.toAddMonoidHom := by
    rw [hh];exact ⟨z,hz,rfl⟩
  obtain ⟨w,hw,hw'⟩ := hm
  exact o.inj hw' ▸ hw

private theorem second_label (D:Fibre e o n) {u v:U n} {a b:ℤ_[2]}
    (units:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hi:Clean I 2) (hj:Clean J 2) (ha:Parameter e o I a) (hb:Parameter e o J b)
    {s:ℂ} (hs:s≠0)
    (hx:scale s ((D.orbit I u).map o.i.toAddMonoidHom)=
      (D.orbit J v).map o.i.toAddMonoidHom) :
    red n a - Dyadic.digit n u = red n b - Dyadic.digit n v := by
  obtain ⟨w,hw,_,hw'⟩ := D.axis hi u
  have hn : w ≠ 0 := fun h => (zero_ne_one : (0:ZMod (2^(n+2))) ≠ 1) (by rw [h,map_zero] at hw';exact hw')
  obtain ⟨x,y,_,hy,h⟩ := from_scale o ⟨w,hw,hn⟩ hs hx
  obtain ⟨k,j,hkj,hj₁,hj₂,hk,hk'⟩ := D.rescale hi hj hy h
  obtain ⟨t,ht,ht'⟩ := D.principal_digit hk hk'
  obtain ⟨s,hs,hs'⟩ := D.principal_digit (u:=u)
    (show D.l j = _ * D.r j by rw [hj₁,hj₂,mul_one]) (hj₂.symm ▸ isUnit_one)
  have hac := ht.mul ha
  rw [hkj] at hac
  have hh := congrArg (red n) (hac.unique (hs.mul hb) units)
  rw [map_add,map_add,ht',hs'] at hh
  linear_combination hh

variable [NeZero N]

theorem coordinate (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N)
    (ιc:AA→+*ℂ) (D:Fibre e o n) (R:Reps A N q) (v:Disk A n) :
    ιc (liftJ ιc (D.genuine π R v) 0)=
      (cusp ((D.orbit (R.rep v.1).val v.2).map o.i.toAddMonoidHom))⁻¹ :=
  congrFun (all_genuine S ho hd D R ιc v) 0

theorem label (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (ιc:AA→+*ℂ) (D:Fibre e o n) (R:Reps A N q)
    {a:ClassGroup A→ℤ_[2]} (ha:Labels (e:=e) (o:=o) R a)
    (v w:Disk A n) (he:liftJ ιc (D.genuine π R v) 0=liftJ ιc (D.genuine π R w) 0) :
    coord a v=coord a w := by
  have eq := congrArg ιc he
  rw [coordinate S ho hd,coordinate S ho hd,inv_inj] at eq
  have hi := (R.hN v.1).smaller hd
  have hj := (R.hN w.1).smaller hd
  obtain ⟨L,hL⟩ := orbit_chart D (R.rep v.1).val v.2 (Ideal.absNorm_pos_of_nonZeroDivisors (R.rep v.1))
    (Ideal.absNorm_mem _)
  obtain ⟨M,hM⟩ := orbit_chart D (R.rep w.1).val w.2 (Ideal.absNorm_pos_of_nonZeroDivisors (R.rep w.1))
    (Ideal.absNorm_mem _)
  rw [←hL,←hM] at eq
  obtain ⟨u,hu',hx⟩ := cusp_equal L M eq
  rw [hL,hM] at hx
  exact second_label D hu hi hj (ha _) (ha _) hu' hx

end Distinguish
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end
