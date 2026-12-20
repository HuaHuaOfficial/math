import ReciprocalSums.DescentCohomology.CTRaw

/-!
# A single tame relation controls the whole class, uniformly in the level

The bound uses column characters on the actual image of the relation,
not a dimension assumption on a cohomology group. It will be applied
to the Weil pairing and one pair of actual tame generators.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ReciprocalSums.DescentCohomology.OddBound
open scoped Classical
variable {W V:Type} [AddCommGroup W] [AddCommGroup V] {k:Type} [Field k]

theorem rank_nullity (f:V→+W) :
    Nat.card V=Nat.card f.range*Nat.card f.ker := by
  have he:=f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rwa [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv] at he

def as_char (f:V→+Additive kˣ) : Multiplicative V →* k where
  toFun x:=((f x.toAdd).toMul:k)
  map_one':=by change ((f 0).toMul:k)=1;rw [map_zero];rfl
  map_mul' x y:=by
    change ((f (x.toAdd+y.toAdd)).toMul:k)=_
    rw [map_add]
    rfl

theorem faithful : Function.Injective (as_char (V:=V) (k:=k)) := by
  intro f g h
  apply AddMonoidHom.ext
  intro x
  exact Additive.toMul.injective (Units.ext (DFunLike.congr_fun h (Multiplicative.ofAdd x)))

theorem few_characters [Finite W] [Finite V] (f:V →+ (W→+Additive kˣ)) :
    Nat.card f.range ≤ Nat.card W := by
  let : Finite f.range:=(Set.finite_range f).to_subtype
  let := Fintype.ofFinite f.range
  let := Fintype.ofFinite (Multiplicative W)
  let j:f.range→Multiplicative W→*k:=fun x=>as_char x.val
  have hi:Function.Injective j:=fun _ _ h=>Subtype.ext (faithful h)
  have hh:=((linearIndependent_monoidHom (Multiplicative W) k).comp j hi).fintype_card_le_finrank
  rwa [Module.finrank_pi,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,
    Nat.card_congr Multiplicative.toAdd] at hh


theorem ratio_bound {m l r s p t:ℕ} (h:0 < m)
    (ha:r*l=m*m) (hb:s*p=l) (hc:m ≤ r*t) (hd:m=p*t) :
    s ≤ t^2 := by
  have hpt:0 < p*t:=hd ▸ h
  have hp:0 < p:=Nat.pos_of_ne_zero (by intro hz;rw [hz,zero_mul] at hpt;omega)
  have ht:0 < t:=Nat.pos_of_ne_zero (by intro hz;rw [hz,mul_zero] at hpt;omega)
  have hr:p ≤ r:=Nat.le_of_mul_le_mul_right (hd ▸ hc) ht
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hp hp)
  calc
    s*(p*p) = p*l := by rw [←hb];ring
    _ ≤ r*l := Nat.mul_le_mul_right _ hr
    _ = t^2*(p*p) := by rw [ha,hd];ring

variable [Finite V]

def inside (D:V×V→+V) (u:V→+V×V) (h:∀x,D (u x)=0) : V→+D.ker :=
  u.codRestrict D.ker h

omit [Finite V] in
theorem cod_ker (D:V×V→+V) (u:V→+V×V) (h:∀x,D (u x)=0) :
    (inside D u h).ker=u.ker := by
  ext x
  exact ⟨fun he=>congrArg Subtype.val he,fun he=>Subtype.ext he⟩

theorem bound_classes (D:V×V→+V) (u:V→+V×V) (h:∀x,D (u x)=0)
    (χ:V→+(D.range→+Additive kˣ)) (hd:χ.ker ≤ u.ker) :
    Nat.card (D.ker ⧸ (inside D u h).range)≤(Nat.card u.ker)^2 := by
  have ha:=rank_nullity D
  rw [Nat.card_prod] at ha
  have hb:=rank_nullity (inside D u h)
  rw [cod_ker] at hb
  have hc:Nat.card V≤Nat.card D.range * Nat.card u.ker :=
    (rank_nullity χ).trans_le (Nat.mul_le_mul (few_characters χ)
      (Nat.card_le_card_of_injective (fun x:χ.ker=>(⟨x.val,hd x.property⟩:u.ker))
        (fun _ _ h=>Subtype.ext (congrArg (fun z:u.ker=>z.val) h))))
  exact ratio_bound Nat.card_pos ha.symm
    (inside D u h).range.card_eq_card_quotient_mul_card_addSubgroup.symm hc hb

theorem exponent {A:Type} [AddCommGroup A] [Finite A] {a c:ℕ} (x:A)
    (h:(2:ℕ)^a • x=0) (hc:Nat.card A≤c) : (2:ℕ)^c • x=0 := by
  obtain ⟨u,hu⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero h)
  have ht:2^u ≤ c:=by rw [←hu.2];exact addOrderOf_le_card.trans hc
  have hx:u ≤ c:=(show u<2^u from Nat.lt_two_pow_self).le.trans ht
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hu.2];exact pow_dvd_pow _ hx)

theorem principal (D:V×V→+V) (u:V→+V×V) (h:∀x,D (u x)=0)
    (χ:V→+(D.range→+Additive kˣ)) (hd:χ.ker ≤ u.ker) {a c:ℕ}
    (he:∀x:V,(2:ℕ)^a • x=0) (hc:Nat.card u.ker ≤ c) (w:V×V) (hw:D w=0) :
    ∃x:V,u x=(2:ℕ)^(c^2) • w := by
  let f:=inside D u h
  let y:D.ker:=⟨w,hw⟩
  have hh:(2:ℕ)^a • y=0:=Subtype.ext (Prod.ext (he _) (he _))
  have hm:=exponent (a:=a) (QuotientAddGroup.mk' f.range y)
    (by rw [←map_nsmul,hh,map_zero])
    ((bound_classes D u h χ hd).trans (Nat.pow_le_pow_left hc 2))
  rw [←map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff] at hm
  obtain ⟨x,hx⟩:=hm
  exact ⟨x,congrArg Subtype.val hx⟩

end ReciprocalSums.DescentCohomology.OddBound
end
