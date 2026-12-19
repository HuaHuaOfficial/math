import ReciprocalSums.DescentCohomology.CTQuartet

/-!
# Degree-four cochain induction, without a choice of presentation

Use the genuine cyclic quotient ψ of the given absolute group.
The regular coordinate j is sent to (1+X)^j; translation then
becomes the true action, to degree 3.  We preserve the three bits of
coboundaries and do not replace an inertial condition by a count.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000

noncomputable section
namespace ReciprocalSums.DescentCohomology.Quartet
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar ReciprocalSums.TameSymbols ReciprocalSums.RayClassGroups
open Filter PowerSeries ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.First
open scoped Classical Topology

abbrev Four := ZMod 4
abbrev Free := {i : Four // i≠0}
abbrev Adjust := Free → ZMod 2

theorem three_bits : Nat.card Adjust=8 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card]
  have h : Fintype.card Free=3 := by decide
  rw [h]; decide

def extend (z : Adjust) (i : Four) : ZMod 2 :=
  if h : i≠0 then z ⟨i,h⟩ else 0

theorem zero_extend (z : Adjust) : extend z 0=0 := by simp [extend]

theorem push (x : PS) (n : ℕ) : coeff (n+1) (x*X)=coeff n x :=
  by simpa only [pow_one] using coeff_mul_X_pow x 1 n

theorem degree {i j : ℕ} (h : j < i) : coeff i (twist j)=0 := by
  induction j generalizing i with
  | zero =>
    rw [twist,pow_zero,coeff_one,ite_eq_right h.ne']
  | succ j ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
    rw [twist_add,show twist 1=1+X by rw [twist,pow_one],mul_add,mul_one,map_add,
      push,ih (by omega),ih (by omega),add_zero]

def screen : PS →ₗ[ZMod 2] ZMod 2 := coeff 0+coeff 1+coeff 2+coeff 3

theorem picks {i : ℕ} (hi : i<4) : screen (twist i)=(if i=0 then 1 else 0) := by
  rcases i with _|i
  · simp [screen,twist]
  rw [twist_add,show twist 1=1+X by rw [twist,pow_one],mul_add,mul_one,map_add,ite_eq_right (Nat.succ_ne_zero _)]
  change coeff 0 (twist i)+coeff 1 (twist i)+coeff 2 (twist i)+coeff 3 (twist i)+
    (coeff 0 (twist i*X)+coeff 1 (twist i*X)+coeff 2 (twist i*X)+coeff 3 (twist i*X))=_
  rw [degree (by omega : i<3),push _ 0,push _ 1,push _ 2]
  simp only [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,mul_zero,add_zero,zero_add]
  exact (by decide : ∀ a b c : ZMod 2, a+b+c+(a+b+c)=0) _ _ _

def poly (v : Four → ZMod 2) : PS := ∑ i, C (v i)*twist i.val

theorem read (v : Four → ZMod 2) : screen (poly v)=v 0 := by
  have hs (i : Four) : screen (C (v i)*twist i.val)=v i*screen (twist i.val) := by
    simp only [screen,LinearMap.add_apply,coeff_C_mul,mul_add]
  rw [poly,map_sum,Finset.sum_eq_single 0]
  · rw [hs,picks (ZMod.val_lt _),ZMod.val_zero,ite_eq_left rfl,mul_one]
  · intro j _ hd
    rw [hs,picks (ZMod.val_lt _),ite_eq_right (show j.val≠0 by intro hj; apply hd; rw [← ZMod.natCast_zmod_val j,hj,Nat.cast_zero]),mul_zero]
  simp

theorem high (v : Four → ZMod 2) {i : ℕ} (hi : 3 < i) : coeff i (poly v)=0 := by
  rw [poly,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul,degree ((show j.val<4 from ZMod.val_lt j).trans_le hi),mul_zero]

theorem shifting {b i : ℕ} {d : Four} (hd : (b:Four)=d) (hi : i≤3)
    (v w : Four → ZMod 2) :
    coeff i (poly (fun j => v j + w (j-d)))=
      coeff i (poly v+twist b*poly w) := by
  simp only [poly,map_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum,map_sum]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.subRight d) (fun j =>
    coeff i (twist b * (C (w j)*twist j.val))))
  apply Finset.sum_congr rfl
  intro j _
  have hh : j.val ≡ b+(j-d).val [MOD (2^2)] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    change j=(b:Four)+(j-d)
    rw [hd]; abel
  rw [mul_left_comm (twist b),←twist_add,coeff_C_mul,coeff_C_mul]
  have h : i<2^2 := by omega
  change w (j-d)*coeff i (twist j.val) = w (j-d)*coeff i (twist (b+(j-d).val))
  rw [twist_low h j.val,twist_low h (b+(j-d).val),show j.val%(2^2)=(b+(j-d).val)%(2^2) from hh]

variable {K : Type} [Field K] {ξ : Γ K →* Digit 2} {q : Γ K → ZMod 2}
  {s : Γ K → ℕ}

def send (ξ : Γ K →* Digit 2) (a : Four → Γ K) (i : Four) (σ : Γ K) :=
  (a i)⁻¹*σ*a (i-(ξ σ).toAdd)

theorem into {a : Four → Γ K} (ha : ∀ i, (ξ (a i)).toAdd=i) (i : Four) (σ : Γ K) :
    send ξ a i σ∈ξ.ker := by
  change ξ _=1
  rw [send,map_mul,map_mul,map_inv]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul,toAdd_inv,ha,toAdd_one]
  abel

theorem section_zero (hu : Function.Surjective ξ) :
    ∃ a : Four → Γ K, a 0=1 ∧ ∀ i, (ξ (a i)).toAdd=i := by
  choose f hf using fun i : Four => hu (Multiplicative.ofAdd i)
  refine ⟨fun i => if i=0 then 1 else f i,by simp,fun i => ?_⟩
  dsimp only
  split
  · subst i; rw [map_one];rfl
  rw [hf];rfl

theorem pack (he : Continuous ξ) {a : Four → Γ K} (h₀ : a 0=1)
    (ha : ∀ i, (ξ (a i)).toAdd=i)
    (hs : ∀ σ, (s σ:Four)=(ξ σ).toAdd) (hq : CharOn ξ.ker q)
    (z : Adjust) :
    ∃ x : Chunk (fun σ => twist (s σ)) 3,
      (∀ σ, screen (x.val σ)=q (σ*a (-(ξ σ).toAdd))+extend z (-(ξ σ).toAdd)) ∧
      ∀ σ, ξ σ=1 → (∀ t : Γ K, q (t*σ*t⁻¹)=0) → x.val σ=0 := by
  let r (σ : Γ K) (i : Four) := q (send ξ a i σ) + extend z (i-(ξ σ).toAdd)-extend z i
  have hr (σ τ : Γ K) (i : Four) : r (σ*τ) i=r σ i+r τ (i-(ξ σ).toAdd) := by
    have ht : send ξ a i (σ*τ)=send ξ a i σ*send ξ a (i-(ξ σ).toAdd) τ := by
      unfold send
      rw [map_mul,toAdd_mul,sub_add_eq_sub_sub]
      group
    unfold r
    rw [ht,hq.2 _ (into ha _ _) _ (into ha _ _),map_mul,toAdd_mul,
      sub_add_eq_sub_sub]
    abel
  have hloc : Loc r := by
    intro σ
    have ha' (i : Four) : ∀ᶠ τ in 𝓝 σ,
        q ((a i)⁻¹*τ*a (i-(ξ σ).toAdd))=q ((a i)⁻¹*σ*a (i-(ξ σ).toAdd)) :=
      hq.1.pre (show Continuous (fun τ : Γ K => (a i)⁻¹*τ*a (i-(ξ σ).toAdd)) from
        (continuous_const.mul continuous_id).mul continuous_const) σ
    have he' : ∀ᶠ τ in 𝓝 σ, ξ τ=ξ σ := he.continuousAt.eventually
      ((isOpen_discrete ({ξ σ}:Set (Digit 2))).eventually_mem (Set.mem_singleton _))
    filter_upwards [he',eventually_all.mpr ha'] with τ ht ht'
    funext i
    simp only [r,send,ht,ht' i]
  refine ⟨⟨fun σ => poly (r σ),fun i hi => ⟨?_,?_⟩,fun _ _ hj => high _ hj⟩,?_,?_⟩
  · intro σ
    filter_upwards [hloc σ] with τ ht
    rw [ht]
  · intro σ τ
    dsimp only
    rw [show r (σ*τ)=fun i => r σ i+r τ (i-(ξ σ).toAdd) from funext (hr σ τ)]
    exact shifting (hs σ) hi _ _
  · intro σ
    rw [read]
    simp only [r,send,h₀,inv_one,one_mul,zero_sub,zero_extend,sub_zero]
  intro σ hσ hq'
  have hh (i : Four) : r σ i=0 := by
    rw [show r σ i=q (send ξ a i σ)+extend z (i-(ξ σ).toAdd)-extend z i from rfl]
    have hg : q ((a i)⁻¹*σ*a i)=0 := by simpa only [inv_inv] using hq' ((a i)⁻¹)
    simp only [send,hσ,toAdd_one,sub_zero,hg,zero_add,sub_self]
  simp only [poly,hh,map_zero,zero_mul,Finset.sum_const_zero]


theorem copies {Z : Type} {I : Set (Γ K)}
    (he : Continuous ξ) (hu : Function.Surjective ξ)
    (hs : ∀ σ, (s σ:Four)=(ξ σ).toAdd) (hI : ∀ σ∈I, ξ σ=1)
    (v : Z → Γ K → ZMod 2) (hq : ∀ z, CharOn ξ.ker (v z))
    (hv : ∀ z, ∀ σ∈I, ∀ t : Γ K, v z (t*σ*t⁻¹)=0)
    (hi : ∀ z w, (∀ σ∈ξ.ker, v z σ=v w σ) → z=w) :
    ∃ x : Z × Adjust → Chunk (fun σ => twist (s σ)) 3,
      Function.Injective x ∧ ∀ z, ∀ σ∈I, (x z).val σ=0 := by
  obtain ⟨a,h₀,ha⟩ := section_zero hu
  choose b hb using fun z : Z × Adjust => pack he h₀ ha hs (hq z.1) z.2
  refine ⟨b,?_,fun z σ h => (hb z).2 σ (hI σ h) (hv z.1 σ h)⟩
  rintro ⟨z,x⟩ ⟨w,y⟩ h
  have hh (σ : Γ K) :
      v z (σ*a (-(ξ σ).toAdd))+extend x (-(ξ σ).toAdd)=
        v w (σ*a (-(ξ σ).toAdd))+extend y (-(ξ σ).toAdd) := by
    exact ((hb (z,x)).1 σ).symm.trans
      ((congrArg (fun d => screen (d.val σ)) h).trans ((hb (w,y)).1 σ))
  have hw : z=w := by
    refine hi z w (fun σ hσ => ?_)
    change ξ σ=1 at hσ
    simpa only [hσ,toAdd_one,neg_zero,h₀,mul_one,zero_extend,add_zero] using hh σ
  subst w
  have hxy : x=y := by
    funext i
    have eq := add_left_cancel (hh (a (-i.val)))
    simpa only [ha,neg_neg,extend,dite_eq_left i.prop] using eq
  rw [hxy]

end ReciprocalSums.DescentCohomology.Quartet

namespace ReciprocalSums.DescentCohomology.Quartet
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IsDedekindDomain Ideal IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar ReciprocalSums.TameSymbols Filter ReciprocalSums.DescentCohomology.Support ReciprocalSums.DescentCohomology.Two
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Tame ReciprocalSums.TateModule
open scoped Pointwise Classical Topology

variable {K L : IntermediateField ℚ AA}
  {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
  {N n : ℕ} {F : K →+* ℚ_[2]} {S : Finset ℕ}
  {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}

def ind (ξ : Γ K →* Digit 2) (σ : Γ K) : ZMod 2 :=
  if ξ σ=1 then 0 else 1

theorem ind_zero {ξ : Γ K →* Digit 2} (σ : Γ K) :
    ind ξ σ=0 ↔ σ∈ξ.ker := by
  simp [ind,MonoidHom.mem_ker]

theorem root_char {ξ : Γ K →* Digit 2} (he : Intertwines i ρ) (hc : Cut ρ (ind ξ) L)
    (x : Lˣ) :
    ∃ (z : AA) (q : Γ K → ZMod 2), z^2=((x:L):AA) ∧ Ray ρ (ind ξ) q z ∧ CharOn ξ.ker q := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((x:L):AA) (by decide : 0 < (2:ℕ))
  have hz' : z≠0 := by
    intro h
    exact (map_ne_zero_iff _ (algebraMap L AA).injective).mpr x.ne_zero (by
      change ((x:L):AA)=0
      rw [←hz,h,zero_pow (by decide : (2:ℕ)≠0)])
  let q : Γ K → ZMod 2 := fun σ => if (ρ σ).val z=z then 0 else 1
  have hq : Ray ρ (ind ξ) q z := by
    refine ⟨hz',fun σ hσ => ?_⟩
    have heq : ((ρ σ).val z)^2=z^2 := by
      rw [←map_pow,hz]
      exact (mem_fixingSubgroup_iff L _).mp ((hc.2 σ).mp hσ) _ (x:L).property
    by_cases hx : (ρ σ).val z=z
    · simp [q,sgnB,hx]
    exact ((sq_eq_sq_iff_eq_or_eq_neg.mp heq).resolve_left hx).trans
      (by simp [q,sgnB,hx])
  refine ⟨z,q,hz,hq,⟨?_,?_⟩⟩
  · intro σ
    filter_upwards [loc_eval he z σ] with τ hτ
    unfold q
    rw [hτ]
  intro σ hσ τ hτ
  apply sgnB_inj (k:=ℚ)
  apply mul_right_cancel₀ hz'
  rw [←hq.2 _ ((ind_zero _).mpr (ξ.ker.mul_mem hσ hτ)),map_mul,Subgroup.coe_mul,
      AlgEquiv.mul_apply,hq.2 _ ((ind_zero _).mpr hτ),map_mul,sgnB_map,
      hq.2 _ ((ind_zero _).mpr hσ),sgnB_add]
  ring

theorem shave_onto (n : ℕ) : Function.Surjective (shave n) := by
  intro j
  refine ⟨Multiplicative.ofAdd (j.toAdd.val:ℤ_[2]),?_⟩
  apply Multiplicative.toAdd.injective
  change digits n (j.toAdd.val:ℤ_[2])=j.toAdd
  rw [map_natCast,ZMod.natCast_zmod_val]

theorem project_cast (hn : 2≤n) (σ : Γ K) :
    ((dir ρ θ n σ).toAdd.val:Four)=(dir ρ θ 2 σ).toAdd := by
  exact (ZMod.cast_eq_val _).symm.trans (PadicInt.cast_toZModPow (p:=2) 2 n hn
    (θ (ρ σ)).toAdd)


/-- Every global squareclass with support in U yields a complete
quartet on the original Γ.  The three independent changes of section
have to be retained before imposing the strict dyadic zero. -/
theorem lower [NumberField L] (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) (hz : Separated ρ F) (hn : 2≤n)
    (hc : Cut ρ (ind (dir ρ θ 2)) L)
    (U : Finset (Place L)) (hu : ∀ w∈U, (2:𝓞 L)*N∈w.asIdeal)
    [Finite (Tame.Scalar 3 (series (dir ρ θ n)) ρ N F)] :
    2^(Fintype.card (InfinitePlace L)+U.card)*8 ≤
      Nat.card (Tame.Scalar 3 (series (dir ρ θ n)) ρ N F)*512 := by
  let ξ := dir ρ θ 2
  have hct : Continuous ξ := (shave_cont 2).comp (hθ.1.comp hρ)
  have honto : Function.Surjective ξ :=
    (shave_onto 2).comp (hθ.2.1.comp he.bijective.2)
  obtain ⟨W,hw,hW⟩ := many L U
  have hpos := Fintype.card_pos (α:=InfinitePlace L)
  rw [NumberField.Units.rank,Nat.sub_add_cancel hpos] at hw
  have hWpos : W.Nonempty := Finset.card_pos.mp (by rw [hw]; positivity)
  let : Nonempty ↥W := by obtain ⟨w,h⟩ := hWpos;exact ⟨⟨w,h⟩⟩
  choose u hu' hu'' using fun a : ↥W => hW a.prop
  choose z q hm using fun a => root_char he hc (u a)
  have hI : ∀ σ∈away ρ N, ξ σ=1 := by
    intro σ h
    change shave 2 (θ (ρ σ))=1
    rw [odd_one hθ (smaller h),map_one]
  have h₀ : ∀ σ∈away ρ N, ind ξ σ=0 := fun σ h =>
    (ind_zero _).mpr (hI σ h)
  have hram (a : ↥W) : ∀ σ∈away ρ N, q a σ=0 := by
    refine lower_ram ?_ hc (hm a).2.1 (hm a).1 h₀
    intro w h
    rw [show (w.valuationOfNeZero (u a)).toAdd=0 from
      neg_eq_zero.mp (hu' a _ (fun h' => h (hu w h')))]
    exact dvd_zero _
  obtain ⟨x,hi,hx⟩ := copies hct honto (project_cast (θ:=θ) (ρ:=ρ) hn) hI
    q (fun a => (hm a).2.2) (fun a σ h t => hram a _ (First.away_conj h t))
    (fun a b h => Subtype.ext
      ((hu'' a).symm.trans (((hm a).2.1.class_eq (hm b).2.1
        (hm a).1 (hm b).1 he hc (fun σ hσ => h σ ((ind_zero _).mp hσ))).trans (hu'' b))))
  have hl := fibers hρ he.bijective hθ hz hn x hi hx
  rwa [Nat.card_prod,three_bits,Nat.card_eq_fintype_card,Fintype.card_coe,hw] at hl

end ReciprocalSums.DescentCohomology.Quartet
end
