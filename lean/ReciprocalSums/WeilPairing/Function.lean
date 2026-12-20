import ReciprocalSums.WeilPairing.Rigid
import ReciprocalSums.TraceMatrices.Defect
import ReciprocalSums.Arithmetic.Coboundary

/-! A rational multiplicative character on the geometric curve is trivial.
A regular expression on the affine model is p(x)+q(x)y.  Its norm has odd
degree on the cubic side, so infinite vanishing is a polynomial identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves Filter WeierstrassCurve Polynomial ReciprocalSums.TraceMatrices
open scoped Classical
variable {k:Type} [Field k] {m:k}

abbrev UnitsAdd (k:Type) [Field k] := Additive kˣ
def scalar (v:UnitsAdd k) : k := v.toMul.val
@[simp] theorem scalar_zero : scalar (0:UnitsAdd k)=1:=rfl
@[simp] theorem scalar_add (x y:UnitsAdd k) : scalar (x+y)=scalar x*scalar y:=rfl
@[simp] theorem scalar_neg (x:UnitsAdd k) : scalar (-x)=(scalar x)⁻¹:=by
  apply mul_right_cancel₀ (show scalar x≠0 from x.toMul.ne_zero)
  rw [inv_mul_cancel₀ (show scalar x≠0 from x.toMul.ne_zero)]
  exact x.toMul.inv_val
@[simp] theorem scalar_ne (x:UnitsAdd k) : scalar x≠0:=x.toMul.ne_zero
theorem scalar_inj : Function.Injective (@scalar k _) :=
  fun _ _ h=>Additive.toMul.injective (Units.ext h)
@[simp] theorem scalar_one (x:UnitsAdd k) : scalar x=1 ↔ x=0 := by
  change scalar x=scalar (0:UnitsAdd k) ↔ _
  exact scalar_inj.eq_iff

def ab : Points m → k
  | .zero=>0
  | .some x _ _=>x
def ord : Points m → k
  | .zero=>0
  | .some _ y _=>y

theorem ord_square (z:Points m) : (ord z)^2=(cubic m).eval (ab z):=by
  cases z with
  | zero=>simp [ord,ab]
  | some x y h=>simpa only [ab,ord,cubic_eval] using equation.mp h.1

theorem few_x [IsAlgClosed k] (c:k) :
    Set.Finite ((ab (m:=m)) ⁻¹' ({c}:Set k)) := by
  obtain ⟨r,hr⟩:=IsAlgClosed.exists_pow_nat_eq (c*(c-1)*(c-m)) (show 0<2 by decide)
  let mk (y:k):Points m:=if h:(E m).Nonsingular c y then .some c y h else 0
  apply (Set.finite_singleton (0:Points m) |>.insert (mk r) |>.insert (mk (-r))).subset
  rintro (_|⟨x,y,h⟩) he
  · exact Or.inr (Or.inr rfl)
  change x=c at he
  subst x
  have hx:y^2=r^2 := (equation.mp h.1).trans hr.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h₁|h₁
  · subst y
    exact Or.inr (Or.inl (by simp [mk,h]))
  · subst y
    exact Or.inl (by simp [mk,h])

theorem eventually_ne_x [IsAlgClosed k] (c:k) : ∀ᶠ z:Points m in cofinite,ab z≠c :=
  ((few_x (m:=m) c).eventually_cofinite_notMem).mono fun _ h=>h

def lin (p q:k[X]) (z:Points m) := p.eval (ab z)+q.eval (ab z)*ord z

theorem lin_mul (p q r s:k[X]) (z:Points m) :
    lin (p*r+cubic m*q*s) (p*s+q*r) z = lin p q z*lin r s z := by
  simp only [lin,eval_add,eval_mul,←ord_square z]
  ring

theorem lin_regular [IsAlgClosed k] {p q:k[X]} (h:p≠0 ∨ q≠0) :
    ∀ᶠ z:Points m in cofinite,lin p q z≠0 := by
  have hN:p^2-cubic m*q^2≠0:=by
    by_cases hq:q=0
    · have hp:=h.resolve_right (not_not.mpr hq)
      simpa [hq] using pow_ne_zero 2 hp
    exact norm_nonzero m p hq
  let t:=p^2-cubic m*q^2
  have hf:Set.Finite ((ab (m:=m)) ⁻¹' {x:k|t.IsRoot x}):=by
    have hfin:Set.Finite {x:k|t.IsRoot x}:=by
      apply t.roots.toFinset.finite_toSet.subset
      intro x hx
      exact Multiset.mem_toFinset.mpr ((mem_roots hN).mpr hx)
    exact hfin.preimage' fun x _=>few_x x
  filter_upwards [hf.eventually_cofinite_notMem] with z hz
  intro he
  apply hz
  change t.eval (ab z)=0
  simp only [t,eval_sub,eval_mul,eval_pow,←ord_square z]
  unfold lin at he
  rw [eq_neg_of_add_eq_zero_left he]
  ring

def Ratio (f:Points m→UnitsAdd k) : Prop :=
  ∃p q r s:k[X],∀ᶠ z:Points m in cofinite,
    lin r s z≠0 ∧ scalar (f z)*lin r s z=lin p q z

theorem Ratio.of_chart (f:Points m→UnitsAdd k) (p q:k[X])
    (he:∀ᶠ z:Points m in cofinite,scalar (f z)=lin p q z) : Ratio f := by
  refine ⟨p,q,1,0,?_⟩
  filter_upwards [he] with z hz
  simp [lin] at hz ⊢
  exact hz

theorem Ratio.trivial : Ratio (fun _:Points m=>(0:UnitsAdd k)) := by
  apply Ratio.of_chart _ 1 0
  exact Eventually.of_forall fun z=>by simp [lin]

theorem Ratio.sub {f g:Points m→UnitsAdd k} (hf:Ratio f) (hg:Ratio g) :
    Ratio (fun z=>f z-g z) := by
  obtain ⟨p,q,r,s,h⟩:=hf
  obtain ⟨a,b,c,d,h'⟩:=hg
  refine ⟨p*c+cubic m*q*d,p*d+q*c,r*a+cubic m*s*b,r*b+s*a,?_⟩
  filter_upwards [h,h'] with z hz hy
  rw [lin_mul,lin_mul,←hy.2,←hz.2,sub_eq_add_neg,scalar_add,scalar_neg]
  refine ⟨mul_ne_zero hz.1 (mul_ne_zero (scalar_ne _) hy.1),?_⟩
  field_simp

theorem Ratio.add {f g:Points m→UnitsAdd k} (hf:Ratio f) (hg:Ratio g) :
    Ratio (fun z=>f z+g z) := by
  simpa only [zero_sub,sub_neg_eq_add] using hf.sub (Ratio.trivial.sub hg)

variable [CharZero k] [IsAlgClosed k] [DecidableEq k]

omit [CharZero k] [IsAlgClosed k] in
private theorem two_unique (a b:UnitsAdd k)
    (ha:a+a=0) (hb:b+b=0) (h:a=0 ↔ b=0) : a=b := by
  have hh (x:UnitsAdd k) (hx:x+x=0) (h₁:x≠0):scalar x= -1:=by
    have he:scalar x^2=1^2:=by rw [sq,←scalar_add,hx,scalar_zero,one_pow]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left (fun e=>h₁ ((scalar_one _).mp e))
  by_cases h₀:a=0
  · exact h₀.trans (h.mp h₀).symm
  exact scalar_inj ((hh a ha h₀).trans (hh b hb (mt h.mpr h₀)).symm)

theorem Ratio.rigid (hm:m≠0) (hl:m≠1) (f:Points m →+ UnitsAdd k) (hf:Ratio f)
    (z:Points m) : f z=0 := by
  have hh:∀x:Points m,∃ y,y+y=x:=by
    have sq (x:k):IsSquare x:=by
      obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq x (show 0<2 by decide)
      exact (isSquare_iff_exists_sq _).mpr ⟨u,hu.symm⟩
    exact fun x=>half_of_pair hm hl x (sq _) (sq _)
  have hk:=infinite_zero f hh (ReciprocalSums.Selmer.torsion_card hm hl) two_unique
  obtain ⟨p,q,r,s,h⟩:=hf
  have he:∀ᶠ x:Points m in cofinite,f x=0 ↔ lin (p-r) (q-s) x=0:=by
    filter_upwards [h] with x hx
    have hu:lin (p-r) (q-s) x=lin p q x-lin r s x:=by
      simp only [lin,eval_sub]
      ring
    rw [hu,←hx.2,←sub_one_mul,mul_eq_zero,or_iff_left hx.1,sub_eq_zero,scalar_one]
  by_cases hz:p-r=0 ∧ q-s=0
  · have h₀:∀ᶠ x:Points m in cofinite,f x=0:=by
      filter_upwards [he] with x hx
      rw [hx,hz.1,hz.2]
      simp [lin]
    have hsub:Set.Finite ((fun y:Points m=>z+y) ⁻¹' {x|f x≠0}):=
      (eventually_cofinite.mp h₀).preimage (fun _ _ _ _ h'=>add_left_cancel h')
    by_contra e
    apply hk
    apply hsub.subset
    intro x hx
    change f x=0 at hx
    change f (z+x)≠0
    rwa [map_add,hx,add_zero]
  have h₁:p-r≠0 ∨ q-s≠0:=not_and_or.mp hz
  have h₂:∀ᶠ x:Points m in cofinite,f x≠0:=by
    filter_upwards [he,lin_regular (m:=m) h₁] with x h₃ h₄
    exact mt h₃.mp h₄
  exact False.elim (hk (by simpa only [not_not] using eventually_cofinite.mp h₂))

theorem chord_assoc (hm:m≠0) (hl:m≠1)
    {c:Points m→Points m→Points m→UnitsAdd k} {s:Points m→Points m→UnitsAdd k}
    (recip:∀p q x y,edge (c p q) x y =
      edge (c x y) p q + edge (fun t=>edge (s t) x y) p q)
    (hf:∀p q,Ratio (c p q)) (p q r z:Points m) :
    c p q z+c (p+q) r z=c q r z+c p (q+r) z :=
  sub_eq_zero.mp (Ratio.rigid hm hl (associated recip p q r)
    (((hf p q).add (hf (p+q) r)).sub ((hf q r).add (hf p (q+r)))) z)

end ReciprocalSums.WeilPairing
