import ReciprocalSums.Descent.FreyCurves.Model
import ReciprocalSums.CMForms.CMLinear
import ReciprocalSums.KummerTheory.Torus
import ReciprocalSums.Descent.FreyCurves.Gauss
import ReciprocalSums.ModularProjectors.GoodRecord
import ReciprocalSums.Descent.FreyCurves.Local
import ReciprocalSums.CMForms.CMGerm
import ReciprocalSums.ModularProjectors.GoodSlice

/-! No particular half-period labels are part of the source.  The
periods of the minimal integral equation are specified by the two
classical *absolute* invariants, not merely by the homothety class. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open ReciprocalSums.Diophantine.Parity WeierstrassCurve PeriodPair ReciprocalSums.ComplexMultiplication.Analytic
open scoped Classical

variable {L P:PeriodPair} {a b g:ℂ} {d X Y T U V:ℕ} {m:ℚ}

def Actual (W:WeierstrassCurve ℤ) (P:PeriodPair) : Prop :=
  P.g₂=(W.c₄:ℂ)/12 ∧ P.g₃=(W.c₆:ℂ)/216

theorem rigid_periods (h₂:L.g₂=P.g₂) (h₃:L.g₃=P.g₃) : L.lattice=P.lattice := by
  have h := WP.standard L
  obtain ⟨c,hc,hx⟩ := WP.all_values P (℘[L] (L.ω₁/2))
  have hy := P.derivWeierstrassP_sq c hc
  rw [hx,←h₂,←h₃,←L.derivWeierstrassP_sq _ h.na,WP.zero_two L h.ta] at hy
  have hc' : ℘'[P] c=0 := by simpa using hy
  have ht : c+c ∈ P.lattice := by
    simpa only [sub_neg_eq_add] using WP.eq_mod P hc (w:= -c) (by simpa using hc)
      (by rw [P.weierstrassP_neg]) (by rw [P.derivWeierstrassP_neg,hc',neg_zero])
  exact le_antisymm (Rigid.periods h₂.symm hc h.na ht h.ta hx)
    (Rigid.periods h₂ h.na hc h.ta ht hx.symm)

theorem intrinsic {W:WeierstrassCurve ℤ} (h:Actual W L) (h':Actual W P) :
    L.lattice=P.lattice :=
  rigid_periods (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

theorem c₆_value {A B H:ℤ} (hb:B%4=1) (ha:A=B+16*H) :
    2*(model B H).c₆=(2*A-B)*(A-2*B)*(A+B) := by
  have hd : 1^2+4*((B-1)/4+8*H)=B+32*H := by norm_num <;> omega
  subst A
  simp only [c₆,b₂,b₄,b₆,model,hd]
  ring

theorem prescribed (s:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) (D:WP.Mark L a b)
    (he:WP.lam L a b=(m:ℂ))
    (hs:℘[L] b-℘[L] a=(B U V:ℂ)/4) : Actual (curve d X Y U V) L := by
  obtain ⟨E⟩ := Mark.exists_of_periods D.na D.nb D.ta D.tb D.ba
  have hm : (A T U V:ℂ)=(B U V:ℂ)*(m:ℂ) := by
    simpa only [Rat.cast_intCast,Rat.cast_mul] using congrArg (Rat.cast:ℚ→ℂ) (difference s).2
  have hn := sub_ne_zero.mpr D.ba
  have ht := (eq_div_iff hn).mp E.trace
  rw [hs,he] at ht
  have ha : ℘[L] a= -((A T U V:ℂ)+(B U V:ℂ))/12 := by
    linear_combination ht/3 + hm/12
  have hu := (div_eq_iff (pow_ne_zero 2 hn)).mp he
  rw [hs,ha] at hu
  have h₂ : L.g₂=((A T U V:ℂ)^2-(A T U V:ℂ)*B U V+(B U V:ℂ)^2)/12 := by
    linear_combination -4*hu + (B U V:ℂ)/4*hm
  have h₃ := L.derivWeierstrassP_sq a D.na
  rw [WP.zero_two L D.ta,ha,h₂] at h₃
  have hc : (2:ℂ)*((curve d X Y U V).c₆:ℂ)=
      (2*(A T U V:ℂ)-B U V)*((A T U V:ℂ)-2*(B U V:ℂ))*((A T U V:ℂ)+B U V) := by
    exact_mod_cast c₆_value (sign s.zodd).2 (difference s).1
  constructor
  · rw [(inv s).1]
    push_cast
    exact h₂
  · linear_combination h₃ - hc/432

theorem for_target (s:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) (E:Mark L a b)
    (he:WP.lam L a b=(m:ℂ)) (hg:g^2=(B U V:ℂ)) (hn:g≠0) :
    ∃ P:PeriodPair, Actual (curve d X Y U V) P ∧
      ∀ z:ℂ,z∈P.lattice ↔ ∃ w∈L.lattice, z=(2*E.r/g)*w := by
  let u := g/(2*E.r)
  have h : u≠0 := div_ne_zero hn (mul_ne_zero (by norm_num) E.rne)
  let P := pull L u h
  have hP : ∀z:ℂ, u*z∈L.lattice ↔ z∈P.lattice := pull_iff L h
  have hu : u*(a/u)=a := mul_div_cancel₀ _ h
  have hv : u*(b/u)=b := mul_div_cancel₀ _ h
  have D : WP.Mark L a b := ⟨E.ha,E.ta,E.hb,E.tb,fun h => E.hd
    ((WP.nequiv L E.hb E.ha).mpr (.inl h))⟩
  have D' : WP.Mark P (a/u) (b/u) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [←hP,hu]; exact E.ha
    · rw [←hP,mul_add,hu]; exact E.ta
    · rw [←hP,hv]; exact E.hb
    · rw [←hP,mul_add,hv]; exact E.tb
    · rw [←hP,mul_sub,hv,hu]; exact D.sep
  have hL := WP.similar_lam h hP D' (by rw [hu,hv];exact D)
  rw [hu,hv,he] at hL
  refine ⟨P,prescribed s D' hL.symm ?_,?_⟩
  · rw [←WP.similarP h hP,←WP.similarP h hP,hv,hu,←mul_sub,←E.sq,←hg]
    have hv := E.rne
    unfold u
    field_simp <;> ring
  intro z
  rw [←hP,show 2*E.r/g = u⁻¹ by simp only [u,inv_div]]
  constructor
  · exact fun hz => ⟨_,hz,(inv_mul_cancel_left₀ h z).symm⟩
  rintro ⟨w,hw,rfl⟩
  rwa [mul_inv_cancel_left₀ h]

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end

/-! an *integral* quadratic Fourier twist of a genuine lift,
not just a twist of a formal Euler product. The private matrix calculation
(frac, det_one, unimod, transform, intertwine, enact) is the private
ReciprocalSums.ModularProjectors.GoodProject calculation, reused with permission. The reindexing
here must preserve the signs of all the translates, not just permute them. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open ReciprocalSums.ModularForms.Projector CM.QSeries UpperHalfPlane Matrix ZMod
open scoped Classical Real MatrixGroups

variable {M r p:ℕ} {γ:SL(2,ℤ)} {F:ℍ→ℂ} {b:ℕ→ℂ} {L:PeriodPair}
private theorem frac (γ : SL(2,ℤ)) (z : ℍ) :
    ((γ•z:ℍ):ℂ)=((γ 0 0:ℂ)*z+(γ 0 1:ℂ))/((γ 1 0:ℂ)*z+(γ 1 1:ℂ)) := by
  rw [coe_specialLinearGroup_apply γ z]
  simp

private theorem det_one (γ : SL(2,ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0=1 := by
  have h := γ.property
  rwa [Matrix.det_fin_two] at h

private def unimod (a b c d : ℤ) (h : a*d-b*c=1) : SL(2,ℤ) :=
  ⟨!![a,b;c,d],by rw [Matrix.det_fin_two];exact h⟩

private theorem transform {a b c d i j s : ℤ}
    (hc : s^2 ∣ c) (h : a*d-b*c=1) (hk : s ∣ i*d-j*a) :
    ∃ A B D : ℤ, A*D-B*c=1 ∧ s*A=s*a+i*c ∧
      s*B + A*j=s*b+i*d ∧ s*D+c*j=s*d := by
  obtain ⟨t,rfl⟩ := hc
  obtain ⟨k,hk⟩ := hk
  refine ⟨a+i*s*t,b+k-i*j*t,d-j*s*t,?_,?_,?_,?_⟩
  · linear_combination h + s*t*hk
  · ring
  · linear_combination -hk
  · ring

private theorem intertwine {A B D a b c d i j s : ℤ}
    (hA : s*A=s*a+i*c) (hB : s*B + A*j=s*b+i*d) (hD : s*D+c*j=s*d)
    (z : ℂ) (hs : (s:ℂ) ≠ 0) (hne : (c:ℂ)*z+d≠0) :
    ((A:ℂ)*(z+j/(s:ℂ))+B)/((c:ℂ)*(z+j/(s:ℂ))+D) =
      ((a:ℂ)*z+b)/((c:ℂ)*z+d)+i/(s:ℂ) := by
  have h₁ : (s:ℂ)*A=s*(a:ℂ)+i*(c:ℂ) := by exact_mod_cast hA
  have h₂ : (s:ℂ)*B + A*(j:ℂ)=s*(b:ℂ)+i*(d:ℂ) := by exact_mod_cast hB
  have h₃ : (s:ℂ)*D+c*(j:ℂ)=s*(d:ℂ) := by exact_mod_cast hD
  have hd : (c:ℂ)*(z+j/(s:ℂ))+D = (c:ℂ)*z+d := by
    rw [mul_add,add_assoc]
    apply congrArg ((c:ℂ)*z+·)
    field_simp
    linear_combination h₃
  rw [hd,div_eq_iff hne,add_mul _ (i/(s:ℂ)),div_mul_cancel₀ _ hne]
  field_simp
  linear_combination z*h₁+h₂

private theorem enact (hr : 0<r) (hg : (r:ℤ)^2 ∣ γ 1 0) (i j : Fin r)
    (hi : (r:ℤ) ∣ (i.val:ℤ)*γ 1 1-j.val*γ 0 0) :
    ∃ θ : SL(2,ℤ), θ 1 0=γ 1 0 ∧ ∀ z : ℍ, θ • shift j z = shift i (γ • z) := by
  obtain ⟨A,B,D,h,hA,hB,hD⟩ := transform hg (det_one γ) hi
  let θ := unimod A B (γ 1 0) D h
  refine ⟨θ,rfl,fun z => ?_⟩
  have hne : (γ 1 0:ℂ)*z+(γ 1 1:ℂ)≠0 := by
    intro hs
    apply (γ•z:ℍ).ne_zero
    rw [frac]
    exact div_eq_zero_iff.mpr (Or.inr hs)
  have h' := intertwine hA hB hD z (by exact_mod_cast hr.ne') hne
  apply UpperHalfPlane.ext
  change _= ((γ•z:ℍ):ℂ)+(i.val:ℂ)/r
  rw [frac,frac]
  simp only [Int.cast_natCast] at h'
  exact h'


variable [hp:Fact p.Prime]
def index (i:ZMod p) : Fin p := ⟨i.val,ZMod.val_lt _⟩

theorem reindex (hg : (p:ℤ)^2 ∣ γ 1 0) :
    ∃ e:Equiv.Perm (ZMod p), ∀ i:ZMod p,
      quadraticChar (ZMod p) (e i)=quadraticChar (ZMod p) i ∧
      ∃ θ:SL(2,ℤ), θ 1 0=γ 1 0 ∧
        ∀ z:ℍ, θ • shift (index (e i)) z=shift (index i) (γ • z) := by
  have he : (γ 0 0:ZMod p)*γ 1 1=1 := by
    obtain ⟨t,ht⟩ := hg
    have h := det_one γ
    rw [ht] at h
    have ee := congrArg (fun x : ℤ => (x:ZMod p)) h
    simpa [ZMod.natCast_self] using ee
  have hd : (γ 1 1:ZMod p)≠0 := by
    intro h
    apply (one_ne_zero : (1:ZMod p)≠0)
    simpa [h] using he.symm
  let f : ZMod p → ZMod p := fun i => (γ 1 1:ZMod p)^2*i
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ (pow_ne_zero 2 hd) h
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fun i => ⟨?_,?_⟩⟩
  · change quadraticChar (ZMod p) ((γ 1 1:ZMod p)^2*i) = _
    rw [map_mul,quadraticChar_sq_one' hd,one_mul]
  refine enact hp.out.pos hg (index i) (index (f i)) ?_
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [index,ZMod.natCast_zmod_val,f]
  linear_combination -(γ 1 1:ZMod p)*i*he

def twist (p:ℕ) [Fact p.Prime] (F:ℍ→ℂ) (z:ℍ) : ℂ :=
  ∑ i:ZMod p, quadraticChar (ZMod p) i • F (shift (index i) z)

theorem twist_law (p:ℕ) [Fact p.Prime] {G:AddSubgroup ℂ}
    (h:ReciprocalSums.ModularForms.Projector.law M G F) : ReciprocalSums.ModularForms.Projector.law (M*p^2) G (twist p F) := by
  intro γ hg z
  rw [Nat.cast_mul,Nat.cast_pow] at hg
  obtain ⟨e,he⟩ := reindex (p:=p) (γ:=γ) ((dvd_mul_left _ _).trans hg)
  unfold twist
  rw [←Equiv.sum_comp e (fun i => quadraticChar (ZMod p) i • F (shift (index i) z)),
    ←Finset.sum_sub_distrib]
  refine G.sum_mem (fun i _ => ?_)
  obtain ⟨hw,θ,ht,heq⟩ := he i
  rw [hw,←heq,←smul_sub]
  exact G.zsmul_mem (h θ (by rw [ht]; exact (dvd_mul_right _ _).trans hg) _) _

theorem twist_mild (p:ℕ) [Fact p.Prime] (h:F∈mild) : twist p F∈mild := by
  have hs (i:ZMod p) : (fun z => F (shift (index i) z))∈mild := by
    have he : ∀z:ℍ, shift (index i) z=node p (some (index i)) (node p none z) := by
      intro z
      apply UpperHalfPlane.ext
      change (z:ℂ) + ((index i).val:ℂ)/p = ((p:ℂ)*z+(index i).val)/p
      have h₀ : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
      field_simp
    simp_rw [he]
    exact mild_node (mild_node h (some (index i))) (p:=p) none
  convert mild.sum_mem (t:=Finset.univ) (f:=fun i:ZMod p => quadraticChar (ZMod p) i • (fun z => F (shift (index i) z)))
    (fun i _ => mild.zsmul_mem (hs i) (quadraticChar (ZMod p) i)) using 1
  ext z : 1
  simp only [twist,Finset.sum_apply,Pi.smul_apply]

theorem twist_lifted (p:ℕ) [Fact p.Prime] (h:F∈lifted M L) :
    twist p F∈lifted (M*p^2) L :=
  ⟨twist_mild p h.1,twist_law p (G:=L.lattice.toAddSubgroup) h.2⟩

theorem translate (i:ZMod p) (n:ℕ) (z:ℍ) :
    (qt (shift (index i) z))^n = stdAddChar ((n:ZMod p)*i)*(qt z)^n := by
  have hh : ((n*i.val:ℕ):ZMod p)=(n:ZMod p)*i := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [←hh,←Int.cast_natCast,stdAddChar_coe]
  unfold qt
  rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_add]
  change Complex.exp (n*(2*π*Complex.I*((z:ℂ)+(i.val:ℂ)/p))) = _
  push_cast
  congr 1
  ring

theorem twist_series (hp₂:p≠2) (h:series b F) :
    series (fun n => (quadraticChar (ZMod p) n:ℂ)*tau p*b n) (twist p F) := by
  intro z
  let f := fun (i:ZMod p) (n:ℕ) =>
    (quadraticChar (ZMod p) i:ℂ)*(b n*(qt (shift (index i) z))^n)
  have hs : HasSum (fun n => ∑ i:ZMod p, f i n) (twist p F z) := by
    simp only [twist,zsmul_eq_mul]
    exact hasSum_sum (f:=f) (fun i _ => (h (shift (index i) z)).mul_left _)
  refine hs.congr_fun (fun n => ?_)
  dsimp only
  rw [←weight hp₂ n,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [f,translate]
  ring

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end

/-! The missing source is now a modular primitive for a *semistable*
integral equation in Frey coordinates, with rational Fourier coefficients.
Its periods are measured using the actual invariant differential.  We do
not assert existence of that primitive. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open ReciprocalSums.Diophantine.Parity ReciprocalSums.ModularForms.Projector CM.QSeries CM.Return.Landing CM.Velu
open UpperHalfPlane Filter ZMod ReciprocalSums.ComplexMultiplication.Analytic PeriodPair
open scoped Classical Manifold Topology MatrixGroups

variable {L:PeriodPair} {a b:ℂ} {m ε:ℚ} {K M d X Y T U V:ℕ}
         (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark L a b)

theorem target (s:Sample K ε m) :
    ∃ (L:PeriodPair) (a b:ℂ), Nonempty (ReciprocalSums.ComplexMultiplication.Analytic.Mark L a b) ∧
      WP.lam L a b=(m:ℂ) := by
  obtain ⟨L,a,b,h,he⟩ := complex_target (m:ℂ)
    (Rat.cast_ne_zero.mpr s.gates.1.ne') (by exact_mod_cast s.gates.2.1.ne)
  exact ⟨L,a,b,Mark.exists_of_periods h.na h.nb h.ta h.tb h.ba,he⟩

theorem nonzero (s:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m) : (B U V:ℂ)≠0 := by
  apply Int.cast_ne_zero.mpr
  intro h
  have h' := (sign s.zodd).2
  norm_num [h] at h'

def scale (g:ℂ) : ℂ := 2*E.r/g

-- The pullback identity is cross-multiplied: it works even over a
-- branch point where it is illegitimate to divide by the ordinate.
theorem differential (A B:ℤ) {g z:ℂ} (hg:g≠0) (hz:z∉L.lattice) :
    HasDerivAt (fun w => fx A B (WP.x L a b w))
      (scale E g * (2*fy A B g (WP.x L a b z) (E.y z) + fx A B (WP.x L a b z))) z := by
  have hx : HasDerivAt (WP.x L a b) (℘'[L] z/(℘[L] b-℘[L] a)) z :=
    ((WP.diff₁ L hz).sub_const _).div_const _
  have h := (((hx.const_mul (B:ℂ)).sub_const (A:ℂ)).div_const 4)
  have hr := E.rne
  have hb := sub_ne_zero.mpr E.hd
  convert h using 1
  · rfl
  unfold scale fy Mark.y
  field_simp
  <;> ring

/-- A primitive with increments in the true period lattice for
dX/(2Y+X) of the *integral* equation. There is no Eigen requirement. -/
def Source (M:ℕ) (g:ℂ) : Prop :=
    ∃ (F:ℍ→ℂ) (b:ℕ→ℚ), F∈mild ∧ b 0=0 ∧ b 1≠0 ∧
    series (fun n => (b n:ℂ)) F ∧
    ∀ γ:SL(2,ℤ), (M:ℤ) ∣ γ 1 0 → ∀ z:ℍ,
      ∃ u∈L.lattice, F (γ•z)-F z=scale E g*u

def Arrives (M:ℕ) : Prop :=
    ∃ (F:ℍ→ℂ) (b:ℕ→ℚ), F∈lifted M L ∧ b 0=0 ∧ b 1≠0 ∧
       series (fun n => (b n:ℂ)/E.r) F

lemma mild_scale {F:ℍ→ℂ} (h:F∈mild) (c:ℂ) : (fun z => c*F z)∈mild :=
  ⟨MDifferentiable.const_smul c h.1,fun γ => (h.2 γ).const_mul_left c⟩

lemma remove_scale {g:ℂ} (hg:g≠0) (h:Source E M g) :
    ∃ (F:ℍ→ℂ) (b:ℕ→ℚ), F∈lifted M L ∧ b 0=0 ∧ b 1≠0 ∧
       series (fun n => g/(2*E.r)*(b n:ℂ)) F := by
  obtain ⟨F,b,hf,hb,h1,hs,hγ⟩ := h
  refine ⟨fun z => g/(2*E.r)*F z,b,⟨mild_scale hf _,?_⟩,hb,h1,?_⟩
  · intro γ hc z
    obtain ⟨u,hu,he⟩ := hγ γ hc z
    rw [←mul_sub,he,scale]
    have hr := E.rne
    convert hu using 1
    field_simp
  · intro z
    exact ((hs z).mul_left (g/(2*E.r))).congr_fun (fun n => mul_assoc _ _ _)

theorem transfer [Fact U.Prime] [Fact V.Prime] (s:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m)
    (h:Source E M (tau U*tau V)) : Arrives E (M*V^2*U^2) := by
  have hg := joint (U:=U) (V:=V) s.uodd s.vodd
  have hn := nonzero s
  have hg' : tau U*tau V≠0 := fun h => hn (by rw [←hg,h,zero_pow (by decide : 2≠0)])
  obtain ⟨F,b,hf,hb,h1,hs⟩ := remove_scale E hg' h
  let B' := fun n : ℕ => (B U V:ℚ)/2 * quadraticChar (ZMod U) n * quadraticChar (ZMod V) n * b n
  have hn' : (B U V:ℚ)≠0 := Int.cast_ne_zero.mpr (Int.cast_ne_zero.mp hn)
  refine ⟨twist U (twist V F),B',twist_lifted _ (twist_lifted _ hf),?_,?_,?_⟩
  · simp [B',hb]
  · simp [B',hn',h1]
  have H := twist_series s.uodd (twist_series s.vodd hs)
  intro z
  refine (H z).congr_fun (fun n => ?_)
  dsimp [B']
  push_cast
  rw [←hg]
  ring

theorem separates (he:WP.lam L a b=(m:ℂ)) {F:ℍ→ℂ} {b:ℕ→ℚ}
    (h:series (fun n => (b n:ℂ)/E.r) F) (h1:b 1≠0) :
    ∃ z w, periodMap E he (F z)≠periodMap E he (F w) := by
  by_contra! heq
  have hc : ∀ᶠ z:ℍ in atImInfty, F z-F UpperHalfPlane.I ∈L.lattice := by
    refine Eventually.of_forall (fun z => ?_)
    rw [←period_kernel E he,map_sub,heq z UpperHalfPlane.I,sub_self]
  exact (div_ne_zero (Rat.cast_ne_zero.mpr h1) E.rne) (h.rigid L hc (one_ne_zero : (1:ℕ)≠0))

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end

/-! No normalized leading Fourier term is needed on the semistable curve.
Clearing a nonzero index by unnormalized prime transfers preserves each
cusp's boundedness and does not divide periods by any integer. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open ReciprocalSums.Diophantine.Parity ReciprocalSums.ModularForms.Projector CM.QSeries CM.Return.Landing
open UpperHalfPlane Filter ReciprocalSums.ComplexMultiplication.Analytic PeriodPair
open scoped Classical Manifold Topology MatrixGroups

variable {L:PeriodPair} {a b:ℂ} {m ε:ℚ} {K M d X Y T U V:ℕ} {F:ℍ→ℂ}
         (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark L a b)

lemma mild_prime {p:ℕ} [hp:Fact p.Prime] (hf:F∈mild) :
    ReciprocalSums.ModularForms.Projector.U hp.out.pos F ∈ mild := by
  have hs : (∑ i:Fin p, fun z => F (node p (some i) z))∈mild :=
    mild.sum_mem (fun i _ => mild_node hf (some i))
  have he : ReciprocalSums.ModularForms.Projector.U hp.out.pos F =
      ∑ i:Fin p, fun z => F (node p (some i) z) := by
    funext z
    rw [Finset.sum_apply]
    unfold ReciprocalSums.ModularForms.Projector.U ReciprocalSums.ModularForms.Projector.packet
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg F
    apply UpperHalfPlane.ext
    change (z:ℂ)/p + (i.val:ℂ)/p = ((z:ℂ)+i.val)/p
    rw [add_div]
  rwa [he]

abbrev initial (G:AddSubgroup ℂ) (M:ℕ) (r:ℕ) : Prop :=
    ∃ (F:ℍ→ℂ) (b:ℕ→ℚ), F∈mild ∧ b 0=0 ∧ b r≠0 ∧ series (fun n => (b n:ℂ)) F ∧ ReciprocalSums.ModularForms.Projector.law M G F

theorem first (G:AddSubgroup ℂ) {r:ℕ} (hr:0<r) (hf:initial G M r) :
    initial G (M*r) 1 := by
  induction r using Nat.strong_induction_on generalizing M with
  | ind r ih =>
    by_cases he:r=1
    · simpa [he] using hf
    obtain ⟨p,hp,t,he⟩ := Nat.exists_prime_and_dvd he
    subst r
    have ht : 0<t := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hr)
    have hl : t<p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ht
    letI : Fact p.Prime := ⟨hp⟩
    rw [←mul_assoc]
    apply ih t hl ht
    obtain ⟨F,b,h,h0,hrb,hs,hg⟩ := hf
    refine ⟨ReciprocalSums.ModularForms.Projector.U hp.pos F, fun n => p*b (p*n),mild_prime h,?_,?_,?_,
      hg.slice hp.pos (dvd_mul_left _ _) (dvd_mul_right _ _)⟩
    · simp [h0]
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) hrb
    · simpa only [Rat.cast_mul,Rat.cast_natCast] using hs.slice hp.pos

def scaledLattice (g:ℂ) : AddSubgroup ℂ where
  carrier := {w | ∃ z∈L.lattice, w=scale E g*z}
  zero_mem' := ⟨0,L.lattice.zero_mem,(mul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,L.lattice.add_mem hx hy,(mul_add _ _ _).symm⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,L.lattice.neg_mem hx,(mul_neg _ _).symm⟩

-- The only input here is the rational holomorphic primitive for
-- dX/(2Y+X) of the semistable equation. No b₁, Hecke, or old support.
def Unscaled (g:ℂ) (M:ℕ) : Prop :=
   ∃ (f:ℍ→ℂ) (b:ℕ→ℚ), f∈mild ∧ b 0=0 ∧
    series (fun n => (b n:ℂ)) f ∧ ReciprocalSums.ModularForms.Projector.law M (scaledLattice E g) f ∧ ∃ z w, f z ≠ f w

theorem begin_at {g:ℂ} (h:Unscaled E g M) :
    ∃ r:ℕ, 0<r ∧ Source E (M*r) g := by
  obtain ⟨f,b,hf,h0,hs,hγ,z,w,hn⟩ := h
  obtain ⟨r,hr⟩ : ∃ r, b r≠0 := by
    by_contra! hc
    have hz (u:ℍ) : f u=0 := (hs u).unique (by simpa only [hc,Rat.cast_zero,zero_mul] using
      (hasSum_zero : HasSum (fun _ : ℕ => (0:ℂ)) 0))
    exact hn ((hz _).trans (hz _).symm)
  have hpos : 0<r := Nat.pos_of_ne_zero (by rintro rfl;exact hr h0)
  exact ⟨r,hpos,first (scaledLattice E g) hpos ⟨f,b,hf,h0,hr,hs,hγ⟩⟩

theorem descended [Fact U.Prime] [Fact V.Prime] (s:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m)
    (h:Unscaled E (tau U*tau V) M) :
    ∃ r:ℕ, 0<r ∧ Arrives E (M*r*V^2*U^2) := by
  obtain ⟨r,hr,h⟩ := begin_at E h
  exact ⟨r,hr,transfer E s h⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end

/-! All the data external to the marked calculation can be stated for
the original integral equation.  In particular, neither a Legendre
mark nor the choice of sign of the square root enters Weak. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open WeierstrassCurve ReciprocalSums.ModularForms.Projector CM.QSeries
open UpperHalfPlane Filter PeriodPair ReciprocalSums.ComplexMultiplication.Analytic
open scoped Classical Topology MatrixGroups
variable {m ε:ℚ} {d X Y T U V K:ℕ}

def Weak (W:WeierstrassCurve ℤ) : Prop :=
  ∃ P:PeriodPair, Actual W P ∧ ∃ M:ℕ, 1<M ∧
    ∃ (f:ℍ→ℂ) (b:ℕ→ℚ), f∈mild ∧ b 0=0 ∧
      series (fun n => (b n:ℂ)) f ∧ ReciprocalSums.ModularForms.Projector.law M P.lattice.toAddSubgroup f ∧ ∃ z w, f z ≠ f w

theorem obtain_target (s:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m)
    {L:PeriodPair} {a b:ℂ} (E:Mark L a b) (he:WP.lam L a b=(m:ℂ))
    (h:Weak (curve d X Y U V)) :
    ∃ M:ℕ, 1<M ∧ Arrives E M := by
  letI : Fact U.Prime := ⟨s.up⟩
  letI : Fact V.Prime := ⟨s.vp⟩
  have hg := joint s.uodd s.vodd
  have hn : tau U*tau V≠0 := by
    intro he
    exact nonzero s (by rw [←hg,he,zero_pow (by decide : 2≠0)])
  obtain ⟨P,hP,M,hM,f,r,hf,hr,hs,hl,h⟩ := h
  obtain ⟨Q,hQ,hℓ⟩ := for_target s E he hg hn
  rw [intrinsic hP hQ] at hl
  have hl' : ReciprocalSums.ModularForms.Projector.law M (scaledLattice E (tau U*tau V)) f := by
    intro γ hγ z
    exact (hℓ _).mp (hl γ hγ z)
  obtain ⟨k,hk,ht⟩ := descended E s (M:=M) ⟨f,r,hf,hr,hs,hl',h⟩
  refine ⟨_,?_,ht⟩
  have hm : M≤M*k*V^2*U^2 := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hk) (pow_pos s.vp.pos _)) (pow_pos s.up.pos _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  exact hM.trans_le hm

def Stable (W:WeierstrassCurve ℤ) : Prop :=
  HasGoodReduction ℤ_[2] (localModel W 2) ∧
    ∀ p:ℕ, ∀ [Fact p.Prime], HasGoodReduction ℤ_[p] (localModel W p) ∨
      HasMultiplicativeReduction ℤ_[p] (localModel W p)

theorem narrow (s:Sample K ε m) :
    ∃ (d X Y T U V:ℕ), ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m ∧
      Stable (curve d X Y U V) ∧
      ∃ (L:PeriodPair) (a b:ℂ) (E:Mark L a b), WP.lam L a b=(m:ℂ) ∧
        (∃ C:VariableChange ℂ, C • ((curve d X Y U V).map (Int.castRingHom ℂ)) =
          ReciprocalSums.EllipticCurves.E (m:ℂ)) ∧
        (Weak (curve d X Y U V) → ∃ M:ℕ, 1<M ∧ Arrives E M) := by
  obtain ⟨d,X,Y,T,U,V,h⟩ := frame s
  obtain ⟨L,a,b,⟨E⟩,he⟩ := target s
  refine ⟨d,X,Y,T,U,V,h,⟨good_two h,fun p _ => semistable h p⟩,L,a,b,E,he,?_,
    obtain_target h E he⟩
  obtain ⟨g,hg⟩ := IsAlgClosed.exists_pow_nat_eq (B U V:ℂ) (show 0<2 by decide)
  have hn : g≠0 := fun h₀ => nonzero h (by rw [←hg,h₀,zero_pow (by decide : 2≠0)])
  exact ⟨_,exact_change h hg hn⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end
