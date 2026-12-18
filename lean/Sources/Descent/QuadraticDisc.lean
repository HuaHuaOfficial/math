import AstraScalarSlots

/-! Square roots of one over a mixed-characteristic valuation ring.
One modulus works at all primes, including arbitrary ramification
over 2: its roots are ±1+2t z, with z taken modulo 2. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace DotsCurve.Tower.Binary.Disc
open Ideal IsLocalRing Polynomial
open scoped Classical

variable {R:Type} [CommRing R] [IsDomain R] [CharZero R] {t x y:R}
abbrev modBy (t:R) := R ⧸ Ideal.span {t}
abbrev red (t:R) := Ideal.Quotient.mk (Ideal.span {t})

omit [IsDomain R] [CharZero R] in
lemma same : red t x=red t y ↔ t∣x-y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

variable [IsDiscreteValuationRing R]

lemma half (h:4*t∣x^2-1) : (2:R)∣x-1 := by
  rcases ValuationRing.dvd_total (2:R) (x-1) with e|⟨z,hz⟩
  · exact e
  have h0:x-1≠0:=by intro hh;rw [hh,zero_mul] at hz;exact two_ne_zero hz
  obtain ⟨w,hw⟩:=h
  have ho:1+z=z^2*t*w:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    calc
      _=(x-1)*((x-1)+(x-1)*z):=by ring
      _=x^2-1:=by rw [←hz];ring
      _=(x-1)^2*(z^2*t*w):=by
        rw [hw,show (4:R)=2^2 by ring,hz];ring
  exact ⟨z*t*w-1,by
    calc x-1=(x-1)*(1+z-z):=by ring
         _=2*(z*t*w-1):=by rw [ho,hz];ring⟩

lemma signs (h:4*t∣x^2-1) :
    (∃a:R,x=1+2*t*a) ∨ (∃a:R,x= -1+2*t*a) := by
  obtain ⟨b,hb⟩:=half h
  have he:x=1+2*b:=by linear_combination hb
  obtain ⟨w,hw⟩:=h
  have hh:b*(1+b)=t*w:=by
    apply mul_left_cancel₀ (show (4:R)≠0 by norm_num)
    rw [he] at hw
    linear_combination hw
  rcases isUnit_or_isUnit_one_sub_self (-b) with h₁|h₂
  · obtain ⟨u,hu⟩:=(IsUnit.neg_iff b).mp h₁
    right
    refine ⟨↑u⁻¹*w,?_⟩
    rw [←hu] at hh he
    have hv:1+↑u=t*(↑u⁻¹*w):=by
      calc
        _=(↑u⁻¹:R)*(↑u*(1+↑u)):=by rw [←mul_assoc,Units.inv_mul,one_mul]
        _=_:=by rw [hh];ring
    linear_combination he+2*hv
  · rw [sub_neg_eq_add] at h₂
    obtain ⟨u,hu⟩:=h₂
    left
    refine ⟨↑u⁻¹*w,?_⟩
    rw [←hu] at hh
    have hv:b=t*(↑u⁻¹*w):=by
      calc
        _=b*↑u*(↑u⁻¹:R):=by rw [mul_assoc,Units.mul_inv,mul_one]
        _=_:=by rw [hh];ring
    linear_combination he+2*hv

def pick (x:modBy t) : R := Classical.choose (Ideal.Quotient.mk_surjective x)

omit [IsDomain R] [CharZero R] [IsDiscreteValuationRing R] in
lemma picked (x:modBy t) : red t (pick x)=x :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective x)

omit [CharZero R] [IsDiscreteValuationRing R] [IsDomain R] in
lemma root (t x:R) (h:x=1 ∨ x= -1) (a:R) :
    (red (4*t) (x+2*t*a))^2=1 := by
  rw [←map_pow,←map_one (red (4*t)),same]
  rcases h with rfl|rfl
  · exact ⟨a+t*a^2,by ring⟩
  · exact ⟨-a+t*a^2,by ring⟩

omit [IsDiscreteValuationRing R] in
lemma plus (ht:t≠0) (u a b:R) :
    red (4*t) (u+2*t*a)=red (4*t) (u+2*t*b) ↔ red 2 a=red 2 b := by
  rw [same,same]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,mul_left_cancel₀ (mul_ne_zero (show (2:R)≠0 from two_ne_zero) ht) ?_⟩
    linear_combination hc
  · rintro ⟨c,hc⟩
    exact ⟨c,by linear_combination 2*t*hc⟩

omit [IsDiscreteValuationRing R] in
lemma separate (ht:¬IsUnit t) (a b:R) :
    red (4*t) (1+2*t*a)≠red (4*t) (-1+2*t*b) := by
  intro h
  obtain ⟨c,hc⟩:=same.mp h
  apply ht
  apply isUnit_of_dvd_one
  refine ⟨2*c-a+b,mul_left_cancel₀ (show (2:R)≠0 from two_ne_zero) ?_⟩
  linear_combination hc

theorem root_count (ht:t≠0) (hu:¬IsUnit t) :
    Nat.card {x:modBy (4*t) // x^2=1}=2*Nat.card (modBy (2:R)) := by
  let f:Bool × modBy (2:R)→{x:modBy (4*t)//x^2=1}:=fun p=>
    ⟨red (4*t) ((if p.1 then 1 else -1)+2*t*pick p.2),
     root t (if p.1 then 1 else -1) (by cases p.1 <;>simp) (pick p.2)⟩
  have hh:Function.Bijective f:=by
    constructor
    · have au (u:R) (a b:modBy (2:R))
          (h:red (4*t) (u+2*t*pick a)=red (4*t) (u+2*t*pick b)) : a=b:=by
        simpa only [picked] using (plus ht _ _ _).mp h
      rintro ⟨i,a⟩ ⟨j,b⟩ h
      have H:=congrArg Subtype.val h
      apply Prod.ext
      · cases i <;> cases j
        · rfl
        · exact (separate hu (pick b) (pick a) H.symm).elim
        · exact (separate hu (pick a) (pick b) H).elim
        · rfl
      · cases i <;> cases j
        · exact au (-1) a b H
        · exact (separate hu (pick b) (pick a) H.symm).elim
        · exact (separate hu (pick a) (pick b) H).elim
        · exact au 1 a b H
    · rintro ⟨x,hx⟩
      obtain ⟨z,rfl⟩:=Ideal.Quotient.mk_surjective x
      change (red (4*t) z)^2=1 at hx
      rw [←map_pow,←map_one (red (4*t)),same] at hx
      rcases signs hx with ⟨a,rfl⟩|⟨a,rfl⟩
      · exact ⟨(true,red 2 a),Subtype.ext ((plus ht 1 (pick (red 2 a)) a).mpr (picked _))⟩
      · exact ⟨(false,red 2 a),Subtype.ext ((plus ht (-1) (pick (red 2 a)) a).mpr (picked _))⟩
  rw [←Nat.card_congr (Equiv.ofBijective f hh),Nat.card_prod,show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card,Fintype.card_bool]]

theorem roots_to_units (A:Type) [CommRing A] :
    Nat.card (powMonoidHom 2:Aˣ→*Aˣ).ker=Nat.card {x:A // x^2=1} := by
  let f:(powMonoidHom 2:Aˣ→*Aˣ).ker→{x:A // x^2=1}:=
    fun u=>⟨↑u.val,by
      have h:u.val^2=1:=u.property
      rw [←Units.val_pow_eq_pow_val,h,Units.val_one]⟩
  have he:Function.Bijective f:=by
    constructor
    · exact fun _ _ h=>Subtype.ext (Units.ext (congrArg Subtype.val h))
    · rintro ⟨x,hx⟩
      rw [sq] at hx
      exact ⟨⟨⟨x,x,hx,hx⟩,show (⟨x,x,hx,hx⟩:Aˣ)^2=1 from
        Units.ext (by rw [Units.val_pow_eq_pow_val,sq];exact hx)⟩,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f he)

#print axioms signs
#print axioms separate
#print axioms root_count
#print axioms roots_to_units
end DotsCurve.Tower.Binary.Disc

/-! Reduction modulo 4t, where t is any nonzero nonunit, exactly
detects whether an integral unit is a square.  Use an ordinary simple
Hensel lift on X²+yX−tb, never a simple-root assumption at 2. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace DotsCurve.Tower.Binary.Disc
open Ideal IsLocalRing Polynomial
open scoped Classical

variable {R:Type} [CommRing R] {t x y:R}

lemma square_of_unit (u:Rˣ) :
    u ∈ (powMonoidHom 2:Rˣ→*Rˣ).range ↔ IsSquare (u:R) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨↑v,by rw [powMonoidHom_apply,Units.val_pow_eq_pow_val,sq]⟩
  · rintro ⟨v,hv⟩
    have hvu:IsUnit (v*v):=hv ▸ u.isUnit
    obtain ⟨w,rfl⟩:=isUnit_of_mul_isUnit_left hvu
    exact ⟨w,Units.ext (by rw [powMonoidHom_apply,Units.val_pow_eq_pow_val,sq,hv])⟩

variable [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [HenselianRing R (Ideal.span {t})]

omit [CharZero R] in
theorem detected (ht:¬IsUnit t) (hx:IsUnit x) :
    IsSquare (red (4*t) x) ↔ IsSquare x := by
  refine ⟨?_,fun h=>h.map _⟩
  rintro ⟨z,hz⟩
  obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective z
  change red (4*t) x=red (4*t) y*red (4*t) y at hz
  rw [←map_mul,same] at hz
  obtain ⟨b,hb⟩:=hz
  have hy:IsUnit y:=by
    rw [show x=y*y+4*t*b by linear_combination hb] at hx
    rcases isUnit_or_isUnit_of_isUnit_add hx with h|h
    · exact isUnit_of_mul_isUnit_left h
    exact (ht (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h))).elim
  let f:R[X]:=X^2+C y*X+C (-(t*b))
  have hf:f.Monic:=(isMonicOfDegree_add_add_two _ _).monic
  have h₀:f.eval 0∈Ideal.span {t}:=by
    simpa [f,Ideal.mem_span_singleton] using (dvd_mul_right t b)
  have h₁:IsUnit (Ideal.Quotient.mk (Ideal.span {t}) (f.derivative.eval 0)):=by
    apply IsUnit.map
    simpa [f,derivative_pow] using hy
  obtain ⟨w,hw,-⟩:=HenselianRing.is_henselian (I:=Ideal.span {t}) f hf 0 h₀ h₁
  change f.eval w=0 at hw
  have H:w^2+y*w+ -(t*b)=0:=by simpa [f] using hw
  exact ⟨2*w+y,by linear_combination hb-4*H⟩

theorem quotient_size (A:Type) [CommGroup A] [Finite A] :
    (powMonoidHom 2:A→*A).range.index=Nat.card (powMonoidHom 2:A→*A).ker := by
  let f:A→*A:=powMonoidHom 2
  exact mul_right_cancel₀ (Nat.card_pos (α:=f.range)).ne'
    (f.range.index_mul_card.trans (Subgroup.card_ker_mul_card_range f).symm)

theorem unit_size (ht:t≠0) (hu:¬IsUnit t) [Finite (modBy (4*t))] :
    (powMonoidHom 2:Rˣ→*Rˣ).range.index=2*Nat.card (modBy (2:R)) := by
  have ht':Ideal.span {4*t}≠⊤:=by
    rw [Ne,Ideal.span_singleton_eq_top]
    exact fun h=>hu (isUnit_of_mul_isUnit_right h)
  haveI:Nontrivial (modBy (4*t)):=Ideal.Quotient.nontrivial_iff.mpr ht'
  let F:=red (4*t)
  have hsur:Function.Surjective F:=Ideal.Quotient.mk_surjective
  let φ:Rˣ→*(modBy (4*t))ˣ:=Units.map F.toMonoidHom
  have hs:Function.Surjective φ:=surjective_units_map_of_local_ringHom F hsur
    (IsLocalHom.of_surjective F hsur)
  let H:Subgroup (modBy (4*t))ˣ:=(powMonoidHom 2).range
  have hk:(powMonoidHom 2:Rˣ→*Rˣ).range=H.comap φ:=by
    ext u
    change _ ↔ φ u∈(powMonoidHom 2:(modBy (4*t))ˣ→*(modBy (4*t))ˣ).range
    rw [square_of_unit,square_of_unit]
    exact (detected hu u.isUnit).symm
  rw [hk,Subgroup.index_comap_of_surjective _ hs]
  exact (quotient_size _).trans ((roots_to_units _).trans (root_count ht hu))

#print axioms detected
#print axioms unit_size
end DotsCurve.Tower.Binary.Disc
