import DotsFrobEquation

/-! Red73. Full-series detection over the actual residue field.
Characteristic p may be inseparable, and the integer coefficients of
a relation may have arbitrarily high common p-valuation.  No argument
on finite jets is used to cancel a p-multiple. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace DotsCurve.FrobProof
open Inert PowerSeries
open scoped Classical

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {u : ZMod p}

def tau {v : K} (P : Points v) : K := -xx P / yy P

lemma tau_frob (P : Fiber K u) :
    tau (frob K u P) = (tau P)^p := by
  cases P with
  | zero =>
    change (-(0:K) / 0) = (-0 / 0)^p
    simp [(Fact.out : p.Prime).ne_zero]
  | some x y h =>
    change -(x^p) / y^p = (-x / y)^p
    exact ((map_div₀ (frobenius K p) (-x) y).trans
      (congrArg (· / (frobenius K p) y) (map_neg (frobenius K p) x))).symm

lemma p_image (hp : 2<p) (hd : (E (subfield K u)).Δ ≠ 0) (P : Fiber K u) :
    ∃ x : K, tau (p • P) = x^p := by
  let C := ((p:ℤ)+1-Nat.card (Points u)) • P - frob K u P
  have he : frob K u C = p • P := by
    unfold C
    rw [map_sub,map_zsmul,←equation_all hp hd P]
    abel
  exact ⟨tau C,by rw [←he,tau_frob]⟩

lemma p_torsion (hp : 2<p) (hd : (E (subfield K u)).Δ ≠ 0)
    (P : Fiber K u) (hP : p • P = 0) :
    (tau P)^(p^p) = (tau P)^p := by
  let a := (p:ℤ)+1-Nat.card (Points u)
  have he : frob K u P = a • P := by
    apply frob_inj (k:=K) (u:=u)
    rw [map_zsmul]
    exact (add_zero _).symm.trans
      (by simpa only [hP] using equation_all hp hd P)
  have hf (n : ℕ) : (tau P)^(p^n)=tau (a^n • P) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_mul,ih,←tau_frob,map_zsmul,he,←mul_smul,pow_succ a]
  have hz : (p:ℤ) ∣ a^p-a := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,ZMod.pow_card,sub_self]
  obtain ⟨r,hr⟩ := hz
  have ht : a^p • P = a • P := by
    rw [←sub_eq_zero,←sub_smul,hr,mul_comm,mul_smul,natCast_zsmul,hP,smul_zero]
  rw [hf,ht,←he,tau_frob]

variable {k : Type} [Field k] [Algebra k⟦X⟧ K] [IsFractionRing k⟦X⟧ K]

def Tiny (k : Type) [Field k] [Algebra k⟦X⟧ K] (P : Fiber K u) : Prop :=
  P ≠ 0 → ∃ f : k⟦X⟧, f ≠ 0 ∧ constantCoeff f = 0 ∧
    tau P = algebraMap k⟦X⟧ K f

def First (k : Type) [Field k] [Algebra k⟦X⟧ K] (P : Fiber K u) : Prop :=
  ∃ (f : k⟦X⟧) (d : ℕ), 0<d ∧ d<p ∧ f.order=d ∧
    tau P = algebraMap k⟦X⟧ K f

lemma small_not_killed (hp : 2<p) (hd : (E (subfield K u)).Δ ≠ 0)
    (P : Fiber K u) (hP : p • P = 0) (ht : Tiny k P) : P = 0 := by
  by_contra hn
  obtain ⟨f,hf,hf',he⟩ := ht hn
  have e := p_torsion hp hd P hP
  rw [he,←map_pow,←map_pow] at e
  have hq := congrArg PowerSeries.order (IsFractionRing.injective k⟦X⟧ K e)
  rw [order_pow,order_pow,←coe_toNat_order hf] at hq
  have hn' : f.order.toNat ≠ 0 := by
    intro hh
    exact (order_ne_zero_iff_constCoeff_eq_zero.mpr hf')
      ((coe_toNat_order hf).symm.trans (by rw [hh,Nat.cast_zero]))
  have ht' : p^p = p := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn')
    rw [nsmul_eq_mul,nsmul_eq_mul] at hq
    exact_mod_cast hq
  have hlt : p^1 < p^p := pow_lt_pow_right₀ (by omega) (by omega)
  rw [ht',pow_one] at hlt
  exact lt_irrefl _ hlt

lemma first_not_multiple (hp : 2<p) (hd : (E (subfield K u)).Δ ≠ 0)
    (P : Fiber K u) (ht : First k (p • P)) : False := by
  obtain ⟨f,d,hd₀,hdp,ho,he⟩ := ht
  obtain ⟨x,hx⟩ := p_image hp hd P
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective k⟦X⟧ x
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective k⟦X⟧ K)).mpr hb'
  rw [he,div_pow,eq_div_iff (pow_ne_zero _ hn),←map_pow,←map_mul,←map_pow] at hx
  have heq := IsFractionRing.injective k⟦X⟧ K hx
  have ha : a ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : p≠0)] at heq
    have hf : f≠0 := order_eq_top.not.mp (by rw [ho];simp)
    exact mul_ne_zero hf (pow_ne_zero _ hb') heq
  have hd' := congrArg PowerSeries.order heq
  rw [order_mul,order_pow,order_pow,ho,←coe_toNat_order hb',←coe_toNat_order ha,
    nsmul_eq_mul,nsmul_eq_mul] at hd'
  have hm : d+p*b.order.toNat=p*a.order.toNat := by exact_mod_cast hd'
  have hdv : p∣d := (Nat.dvd_add_iff_left (dvd_mul_right p b.order.toNat)).mpr
    (hm.symm ▸ dvd_mul_right p a.order.toNat)
  exact hdp.not_ge (Nat.le_of_dvd hd₀ hdv)

/-- An honest residual map into the points of the formal *field*. A
nonzero integral relation would descend to one with a p-unit coordinate.
Dropping the p-divisible terms leaves a p-multiple, impossible by its
first nonzero order. -/
theorem detects {ι : Type} (hp : 2<p) (hd : (E (subfield K u)).Δ ≠ 0)
    (R : (ι → ℤ) →+ Fiber K u)
    (hbase : ∀ z, Tiny k (R z))
    (hfirst : ∀ z, z ≠ 0 → (∀ i, z i ≠ 0 → ¬(p:ℤ)∣z i) → First k (R z))
    (z : ι → ℤ) (hz : R z=0) : z=0 := by
  have divide (x : ι → ℤ) (hx : R x=0) : ∃ y, x = (p:ℤ) • y ∧ R y=0 := by
    let y : ι → ℤ := fun i => if (p:ℤ)∣x i then x i/p else 0
    let r : ι → ℤ := x-(p:ℤ) • y
    have hr : r = 0 := by
      by_contra hn
      have he := hfirst r hn (by
        intro i h hi
        apply h
        change x i - (p:ℤ)*y i = 0
        have hx' : (p:ℤ)∣x i := by
          change (p:ℤ)∣x i - (p:ℤ)*y i at hi
          simpa only [sub_add_cancel] using dvd_add hi (dvd_mul_right (p:ℤ) (y i))
        rw [show y i=x i/p from ite_eq_left hx',Int.mul_ediv_cancel' hx',sub_self])
      have e : R r = p • (-R y) := by
        unfold r
        rw [map_sub,map_zsmul,hx,zero_sub,natCast_zsmul,smul_neg]
      rw [e] at he
      exact first_not_multiple hp hd _ he
    have he : x = (p:ℤ) • y := sub_eq_zero.mp hr
    rw [he,map_zsmul,natCast_zsmul] at hx
    exact ⟨y,he,small_not_killed hp hd _ hx (hbase y)⟩
  funext j
  change z j = 0
  by_contra hn
  let step (r : ℕ) := ∃ x : ι → ℤ, R x=0 ∧ x j ≠ 0 ∧ (x j).natAbs = r
  have ex : ∃ r,step r := ⟨_,z,hz,hn,rfl⟩
  obtain ⟨x,hx,hj,hdj⟩ := Nat.find_spec ex
  obtain ⟨y,rfl,hy⟩ := divide x hx
  change (p:ℤ)*y j ≠ 0 at hj
  change ((p:ℤ)*y j).natAbs = _ at hdj
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hdj
  have hyj := right_ne_zero_of_mul hj
  have hlt : (y j).natAbs < Nat.find ex := by
    rw [←hdj]
    exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hyj) (by omega)
  exact Nat.find_min ex hlt ⟨y,hy,hyj,rfl⟩

end DotsCurve.FrobProof
#print axioms DotsCurve.FrobProof.p_torsion
#print axioms DotsCurve.FrobProof.small_not_killed
#print axioms DotsCurve.FrobProof.first_not_multiple
#print axioms DotsCurve.FrobProof.detects