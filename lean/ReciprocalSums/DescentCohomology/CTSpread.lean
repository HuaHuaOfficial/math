import ReciprocalSums.DescentCohomology.CTWing
import ReciprocalSums.DescentCohomology.CTWild

/-!
# Two-variable strict cochains for E(m), with its absolute rational Tate axes

The entry (i,j) of a board is the coefficient of t^(b-i)u^(n-j).
Entries outside the bounds are zero. The two translations thus multiply
by t and u. The twist at a Galois element is the binomial expansion
(1+t)^s (1+u)^v on this board. No field or auxiliary group is replaced
when the precision changes.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Spread
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.ResidualRepresentations ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter ReciprocalSums.DescentCohomology.Wires
open scoped Classical Topology

variable {K : IntermediateField ℚ AA} {ρ : Γ K →* K.fixingSubgroup} {m : ℚ} {s v : Γ K → ℕ}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}

abbrev Board (m : ℚ) := ℕ → ℕ → Geom m

def wave (ρ : Γ K →* K.fixingSubgroup) (s v : Γ K → ℕ) (b n : ℕ) (σ : Γ K) : Board m →+ Board m where
  toFun x i j := ∑ k ∈ Finset.range (b+1), (s σ).choose k •
    ∑ l ∈ Finset.range (n+1), (v σ).choose l • act m (ρ σ).val (x (i+k) (j+l))
  map_zero' := by funext i j;simp
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply,ReciprocalSums.Selmer.act_add,smul_add,Finset.sum_add_distrib]

theorem wave_apply (s v : Γ K → ℕ) (b n : ℕ) (σ : Γ K) (x : Board m) (i j : ℕ) :
    wave ρ s v b n σ x i j=∑ k ∈ Finset.range (b+1), (s σ).choose k •
      ∑ l ∈ Finset.range (n+1), (v σ).choose l • act m (ρ σ).val (x (i+k) (j+l)) := rfl

def rows (m : ℚ) (ρ : Γ K →* K.fixingSubgroup) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) : AddSubgroup (Γ K → Board m) where
  carrier := {x |
    (∀ (σ : Γ K) i j, (2:ℕ)^a • x σ i j=0) ∧
    (∀ (σ : Γ K) i j, b < i ∨ n < j → x σ i j=0) ∧
    (∀ i j, Loc (fun σ => x σ i j)) ∧
    (∀ σ ∈ I, x σ=0) ∧ (∀ σ, x (resGal F σ)=0) ∧
    (∀ σ τ, x (σ*τ)=x σ+wave ρ s v b n σ (x τ))}
  zero_mem' := by
    refine ⟨?_,fun _ _ _ _ => rfl, fun _ _ _ => Eventually.of_forall (fun _ => rfl),
      fun _ _ => rfl,fun _ => rfl,?_⟩ <;> simp
  add_mem' := by
    rintro x y ⟨hx,tx,cx,ux,fx,wx⟩ ⟨hy,ty,cy,uy,fy,wy⟩
    refine ⟨fun σ i j => ?_,fun σ i j h => ?_,fun i j σ => ?_,fun σ h => ?_,
      fun σ => ?_,fun σ τ => ?_⟩
    · simp only [Pi.add_apply,smul_add,hx,hy,add_zero]
    · simp only [Pi.add_apply,tx _ _ _ h,ty _ _ _ h,add_zero]
    · filter_upwards [cx i j σ,cy i j σ] with τ he he'
      exact congrArg₂ (·+·) he he'
    · simp only [Pi.add_apply,ux _ h,uy _ h,add_zero]
    · simp only [Pi.add_apply,fx,fy,add_zero]
    simp only [Pi.add_apply,wx,wy,map_add]
    rw [add_add_add_comm]
  neg_mem' := by
    rintro x ⟨hx,tx,cx,ux,fx,wx⟩
    refine ⟨fun σ i j => ?_,fun σ i j h => ?_,fun i j σ => ?_,fun σ h => ?_,
      fun σ => ?_,fun σ τ => ?_⟩
    · simp only [Pi.neg_apply,smul_neg,hx,neg_zero]
    · simp only [Pi.neg_apply,tx _ _ _ h,neg_zero]
    · filter_upwards [cx i j σ] with τ he
      exact congrArg Neg.neg he
    · simp only [Pi.neg_apply,ux _ h,neg_zero]
    · simp only [Pi.neg_apply,fx,neg_zero]
    simp only [Pi.neg_apply,wx,map_neg,neg_add_rev,add_comm]

abbrev Strict (m : ℚ) (ρ : Γ K →* K.fixingSubgroup) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) := ↥(rows m ρ s v I F a b n)

variable (x : Strict m ρ s v I F a b n)

theorem killed : (2:ℕ)^a • x=0 := by
  apply Subtype.ext
  funext σ i j
  exact x.property.1 σ i j

def slide (r q : ℕ) : Module.End ℤ (Strict m ρ s v I F a b n) :=
  AddMonoidHom.toIntLinearMap {
    toFun x := ⟨fun σ i j => x.val σ (r+i) (q+j),by
      obtain ⟨hx,tx,cx,ux,fx,wx⟩ := x.property
      refine ⟨fun _ _ _ => hx _ _ _,fun σ i j h => tx _ _ _ (by omega),
        fun _ _ => cx _ _,fun σ h => ?_,fun σ => ?_,fun σ τ => ?_⟩
      · simp only [ux σ h,Pi.zero_apply]; rfl
      · simp only [fx σ,Pi.zero_apply]; rfl
      funext i j
      simp only [wx,Pi.add_apply,wave_apply,Nat.add_assoc]⟩
    map_zero' := rfl
    map_add' _ _ := rfl }

def T : Module.End ℤ (Strict m ρ s v I F a b n) := slide 1 0
def U : Module.End ℤ (Strict m ρ s v I F a b n) := slide 0 1

theorem t_apply (σ : Γ K) (i j : ℕ) : (T x).val σ i j=x.val σ (i+1) j := by
  change x.val σ (1+i) (0+j)=_
  rw [Nat.zero_add,Nat.add_comm 1 i]

theorem u_apply (σ : Γ K) (i j : ℕ) : (U x).val σ i j=x.val σ i (j+1) := by
  change x.val σ (0+i) (1+j)=_
  rw [Nat.zero_add,Nat.add_comm 1 j]

theorem commute : T (U x)=U (T x) := by
  apply Subtype.ext
  funext σ i j
  rw [t_apply,u_apply,u_apply,t_apply]

theorem t_power (r : ℕ) (σ : Γ K) (i j : ℕ) :
    ((T^r) x).val σ i j=x.val σ (i+r) j := by
  induction r generalizing i with
  | zero => rw [pow_zero,Nat.add_zero] <;> rfl
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp,t_apply,ih]
    rw [show i+1+r=i+(r+1) by omega]

theorem u_power (r : ℕ) (σ : Γ K) (i j : ℕ) :
    ((U^r) x).val σ i j=x.val σ i (j+r) := by
  induction r generalizing j with
  | zero => rw [pow_zero,Nat.add_zero] <;> rfl
  | succ r ih =>
    rw [pow_succ',mul_apply_eq_comp,u_apply,ih]
    rw [show j+1+r=j+(r+1) by omega]

theorem t_zero : (T : Module.End ℤ (Strict m ρ s v I F a b n))^(b+1)=0 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext σ i j
  rw [t_power]
  exact y.property.2.1 σ _ j (Or.inl (by omega))

theorem u_zero : (U : Module.End ℤ (Strict m ρ s v I F a b n))^(n+1)=0 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext σ i j
  rw [u_power]
  exact y.property.2.1 σ i _ (Or.inr (by omega))


def shifts (m : ℚ) (ρ : Γ K →* K.fixingSubgroup) (s v : Γ K → ℕ)
    (I : Set (Γ K)) (F : K →+* ℚ_[2]) (a b n : ℕ) :
    Wing.Datum (Strict m ρ s v I F a b n) where
  a := a
  b := b
  n := n
  T := T
  U := U
  killed := killed
  tzero := t_zero
  uzero := u_zero
  swap := LinearMap.ext commute

theorem near : Loc x.val := by
  intro σ
  have hh : ∀ᶠ τ in 𝓝 σ, ∀ i : Fin (b+1), ∀ j : Fin (n+1),
      x.val τ i j=x.val σ i j :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => x.property.2.2.1 i j σ))
  filter_upwards [hh] with τ ht
  funext i j
  by_cases e : b < i ∨ n < j
  · rw [x.property.2.1 _ i j e,x.property.2.1 _ i j e]
  exact ht ⟨i,by omega⟩ ⟨j,by omega⟩

theorem narrow (h : U x=0) (σ : Γ K) (i j : ℕ) (hj : 0<j) : x.val σ i j=0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [←u_apply,h];rfl

theorem frozen (h : T x=0) (σ : Γ K) (i j : ℕ) (hi : 0 < i) : x.val σ i j=0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [←t_apply,h];rfl

theorem only_anti (h : U x=0) (σ τ : Γ K) (i j : ℕ) :
    wave ρ s v b n σ (x.val τ) i j=∑ k ∈ Finset.range (b+1),
      (s σ).choose k • act m (ρ σ).val (x.val τ (i+k) j) := by
  rw [wave_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    rw [narrow x h τ (i+k) (j+l) (by omega),act_zero,smul_zero]
  simp

theorem only_tame (h : T x=0) (σ τ : Γ K) (i j : ℕ) :
    wave ρ s v b n σ (x.val τ) i j=∑ l ∈ Finset.range (n+1),
      (v σ).choose l • act m (ρ σ).val (x.val τ i (j+l)) := by
  rw [wave_apply,Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    have he (r : ℕ) := frozen x h τ (i+k) (j+r) (by omega)
    simp only [he,act_zero,smul_zero,Finset.sum_const_zero]
  simp

theorem inert {σ : Γ K} (h : U x=0) (hσ : s σ=0)
    (hr : ∀ v : Geom m, (2:ℕ)^a • v=0 → act m (ρ σ).val v=v) (τ : Γ K) :
    x.val (σ*τ)=x.val σ+x.val τ := by
  rw [x.property.2.2.2.2.2]
  congr 1
  funext i j
  rw [only_anti x h,Finset.sum_eq_single 0]
  · rw [Nat.choose_zero_right,one_smul,add_zero,hr _ (x.property.1 τ i j)]
  · intro k _ hk
    rw [hσ,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk),zero_smul]
  simp

section RealPrime
variable {p k d : ℕ} {ε : ℚ} {S : Finset ℕ} {ι : AA ≃ₐ[K] Ω K}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}

theorem inertia_equation (z : Sample k ε m) (he : Intertwines ι ρ) (hc : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ) [Fact p.Prime] (ho : ¬p∣2)
    (hb : ¬p∣Geometry.bad m) {Q : Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) p]
    {σ τ : Γ K} (hf : ∀ y : ZI, Ideal.Quotient.mk Q ((ρ σ).val • y)=
      (Ideal.Quotient.mk Q y)^p) (hτ : InQ Q (ρ τ).val)
    (c : Strict m ρ (Artin.project (Tame.dir ρ θ d)) v I F a b n)
    (hu : U c=0) :
    wave ρ (Artin.project (Tame.dir ρ θ d)) v b n σ (c.val τ)=p • c.val τ := by
  refine TameLift.local_relation he hc ho hf hτ (near c) ?_ (a:=a)
    (fun σ => funext fun i => funext fun j => c.property.1 σ i j)
    _ (c.property.2.2.2.2.2 σ)
  intro g y hg
  have hg' : AtInertia p (ρ g).val := ⟨Q,inferInstance,inferInstance,hg⟩
  have h0 := hθ.2.2.2.1 _ ⟨(ρ g).property,p,Fact.out,ho,hg'⟩
  refine inert c hu ?_ (Geometry.at_odd z ho hb hg') y
  rw [Artin.project,Tame.dir,MonoidHom.comp_apply,MonoidHom.comp_apply,h0,map_one]
  exact ZMod.val_zero

end RealPrime
end ReciprocalSums.DescentCohomology.Spread

namespace ReciprocalSums.DescentCohomology.Transverse
open ReciprocalSums.TateModule ReciprocalSums.DescentCohomology.Dual
open scoped Classical

variable {M : Type} [AddCommGroup M] (U : ReciprocalSums.TateModule.Axes M) (a : ℕ)

def bit (a : ℕ) : Dual.Circle := ↑((1:ℚ)/((2:ℕ)^a:ℕ))

theorem modulus (r : ℤ) : r • bit a=0 ↔ (2:ℤ)^a ∣ r := by
  let : Fact ((0:ℚ)<1) := ⟨zero_lt_one⟩
  have he : addOrderOf (bit a)=(2:ℕ)^a :=
    AddCircle.addOrderOf_period_div (p:=(1:ℚ)) (by positivity)
  rw [←addOrderOf_dvd_iff_zsmul_eq_zero,he]
  simp

def Rule (L : Fin 2 → Dual.Char M) : Prop :=
  ∀ u v : ℤ, L 0 (combine U a u v)=u • bit a ∧
    L 1 (combine U a u v)=v • bit a

/-- The coordinates have the declared order and normalization. No
abstract isomorphism between finite groups is selected. -/
theorem choose_basis : ∃ L : Fin 2 → Dual.Char M, Rule U a L := by
  let f : (ℤ × ℤ) →+ M := {
    toFun x := combine U a x.1 x.2
    map_zero' := by simp [combine]
    map_add' x y := combine_add U a x.1 x.2 y.1 y.2 }
  let g : Dual.Char (ℤ × ℤ) := {
    toFun x := x.1 • bit a
    map_zero' := zero_smul ℤ _
    map_add' x y := add_smul x.1 y.1 (bit a) }
  let k : Dual.Char (ℤ × ℤ) := {
    toFun x := x.2 • bit a
    map_zero' := zero_smul ℤ _
    map_add' x y := add_smul x.2 y.2 (bit a) }
  obtain ⟨r,hr⟩ := descend f g (fun x h => (modulus a x.1).mpr
    (kernel U a (show combine U a x.1 x.2=0 from h)).1)
  obtain ⟨s,hs⟩ := descend f k (fun x h => (modulus a x.2).mpr
    (kernel U a (show combine U a x.1 x.2=0 from h)).2)
  exact ⟨![r,s],fun u v => ⟨hr (u,v),hs (u,v)⟩⟩

variable {U a} {L : Fin 2 → Dual.Char M} {x : M} {F : M →+ M} {B : Mat}

theorem Rule.detect (h : Rule U a L) (hx : (2:ℕ)^a • x=0)
    (hc : ∀ j, L j x=0) : x=0 := by
  have hz : (2:ℤ)^a • x=0 := by
    rwa [show (2:ℤ)^a=↑((2:ℕ)^a) by simp,Nat.cast_smul_eq_nsmul]
  obtain ⟨i,j,rfl⟩ := coordinates U _ hz
  have hi := (modulus a i).mp ((h i j).1.symm.trans (hc 0))
  have hj := (modulus a j).mp ((h i j).2.symm.trans (hc 1))
  have h0 : combine U a i j=combine U a 0 0 :=
    (coordinates_iff U a).mpr (by simpa only [sub_zero] using And.intro hi hj)
  simpa [combine] using h0

theorem congr_mod {z : ℤ_[2]} {i : ℤ} (hz : digits a z=(i : ZMod (2^a))) :
    i • bit a=(digits a z).val • bit a := by
  have hc : (i : ZMod (2^a))=↑((digits a z).val:ℤ) := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,hz]
  rw [←Nat.cast_smul_eq_nsmul (R:=ℤ),←sub_eq_zero,←sub_smul,modulus]
  simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc.symm

theorem Rule.action (h : Rule U a L) (hF : Describes U F B)
    (hx : (2:ℕ)^a • x=0) (k : Fin 2) :
    L k (F x)=∑ d, (digits a (B k d)).val • L d x := by
  have hz : (2:ℤ)^a • x=0 := by
    rwa [show (2:ℤ)^a=↑((2:ℕ)^a) by simp,Nat.cast_smul_eq_nsmul]
  obtain ⟨i,j,rfl⟩ := coordinates U _ hz
  obtain ⟨p,q,hp,hq,hP⟩ := hF.1 a
  obtain ⟨r,s,hr,hs,hQ⟩ := hF.2 a
  change combine U a p q=F (U.P.point a) at hP
  change combine U a r s=F (U.Q.point a) at hQ
  have hh : F (combine U a i j)=i • combine U a p q+j • combine U a r s := by
    rw [hP,hQ,combine,map_add,map_zsmul,map_zsmul]
  rw [hh,map_add,map_zsmul,map_zsmul,Fin.sum_univ_two,(h i j).1,(h i j).2]
  fin_cases k
  · change i • L 0 _ + j • L 0 _= _
    rw [(h p q).1,(h r s).1,congr_mod hp,congr_mod hr,smul_comm i,smul_comm j];rfl
  change i • L 1 _ + j • L 1 _= _
  rw [(h p q).2,(h r s).2,congr_mod hq,congr_mod hs,smul_comm i,smul_comm j];rfl

end ReciprocalSums.DescentCohomology.Transverse

namespace ReciprocalSums.DescentCohomology.Spread
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer PowerSeries ReciprocalSums.TateModule ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Wing
open scoped Classical

variable {K : IntermediateField ℚ AA} {ρ : Γ K →* K.fixingSubgroup} {m : ℚ}
    {s v : Γ K → ℕ} {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}

section Evaluate
variable {M : Type} [AddCommGroup M] (D : Datum M) (l : Dual.Char M) (x : M)

theorem twist_digit (k i : ℕ) :
    coeff i ((1+X : Sheet)^k)=(k.choose i:PowerSeries ℤ_[2]) := by
  have h : (1+X : Sheet)^k=(((1:Polynomial (PowerSeries ℤ_[2]))+
    Polynomial.X)^k).toPowerSeries := by simp
  rw [h,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

theorem eval_twist (z : ℤ_[2]) (k : ℕ) :
    paired D l x (C (C z)*(1+X)^k)=
      ∑ i ∈ Finset.range (D.b+1), (k.choose i) • ((digits D.a z).val • l ((D.T^i) x)) := by
  change (∑ i ∈ Finset.range (D.b+1), ∑ j ∈ Finset.range (D.n+1),
    l (digitAct D ((D.U^j) ((D.T^i) x)) (coeff j (coeff i (C (C z)*(1+X)^k)))))=_
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero,coeff_C_mul,twist_digit,coeff_zero_eq_constantCoeff,map_mul,
      constantCoeff_C,map_natCast,mul_comm,←nsmul_eq_mul,map_nsmul,map_nsmul,
      digitAct_val,map_nsmul]
    rfl
  · intro j _ hj
    rw [coeff_C_mul,twist_digit,←map_natCast (C : ℤ_[2] →+* PowerSeries ℤ_[2]),
      ←map_mul,coeff_C,ite_eq_right hj,map_zero,map_zero]
  simp

end Evaluate

def eval (τ : Γ K) (l : Dual.Char (Geom m)) :
    Dual.Char (Strict m ρ s v I F a b n) where
  toFun x := l (x.val τ 0 0)
  map_zero' := map_zero l
  map_add' x y := map_add l (x.val τ 0 0) (y.val τ 0 0)

def twistBlock (B : Mat) (k p : ℕ) : Matrix (Fin 2) (Fin 2) Sheet :=
  Matrix.of (fun i j => C (C (B i j))*(1+X)^k - if i=j then (p:Sheet) else 0)


set_option maxHeartbeats 410000 in
theorem integrate {M V : Type} [AddCommGroup M] [AddCommGroup V] {A : Axes V}
    {B : Mat} {L : Fin 2 → Dual.Char V} {G : V →+ V} {p q : ℕ}
    (D : Datum M) (l : Fin 2 → Dual.Char M) (x : M) (f : M → V)
    (hl : ∀ i y, l i y=L i (f y)) (ht : ∀ y, (2:ℕ)^D.a • f y=0)
    (hL : Transverse.Rule A D.a L) (hG : Describes A G B)
    (he : (∑ k ∈ Finset.range (D.b+1), q.choose k •
      G (f ((D.T^k) x)))=p • f x) (i : Fin 2) :
    row D l (twistBlock B q p i) x=0 := by
  have hz : (∑ j, paired D (l j) x (if i=j then (p:Sheet) else 0))=
      p • L i (f x) := by
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl,paired_nat,hl]
    · intro j _ hj; rw [ite_eq_right (Ne.symm hj),map_zero]
    simp
  simp only [row,AddMonoidHom.coe_mk,ZeroHom.coe_mk,twistBlock,Matrix.of_apply,map_sub]
  rw [Finset.sum_sub_distrib,hz,sub_eq_zero,←map_nsmul,←he,map_sum]
  simp only [eval_twist,map_nsmul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [hL.action hG (ht _) i,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hl]

set_option maxHeartbeats 480000 in
theorem relation {σ τ : Γ K} {p : ℕ} {A : Axes (Geom m)}
    {L : Fin 2 → Dual.Char (Geom m)}
    (hL : Transverse.Rule A a L)
    (x : Strict m ρ s v I F a b n) (hu : U x=0)
    (hf : wave ρ s v b n σ (x.val τ)=p • x.val τ) (i : Fin 2) :
    row (shifts m ρ s v I F a b n) (fun j => eval τ (L j))
      (twistBlock (matrix A (ReciprocalSums.Shear.rho m) (ρ σ).val) (s σ) p i) x=0 := by
  refine integrate (p:=p) (q:=s σ) (shifts m ρ s v I F a b n)
    (fun j => eval τ (L j)) x (fun y => y.val τ 0 0)
    (fun _ _ => rfl) (fun y => y.property.1 τ 0 0) hL
    (matrix_spec A (ReciprocalSums.Shear.rho m) (ρ σ).val) ?_ i
  change (∑ k ∈ Finset.range (b+1), (s σ).choose k •
      act m (ρ σ).val (((T^k) x).val τ 0 0))=p • x.val τ 0 0
  have h := only_anti x hu σ τ 0 0
  rw [hf,Pi.smul_apply,Pi.smul_apply] at h
  simp only [t_power,Nat.zero_add] at h ⊢
  exact h.symm

end ReciprocalSums.DescentCohomology.Spread

end
