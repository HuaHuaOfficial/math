import DotsTorsionBound

/-! CP225a. Direct Kummer descent for the actual geometric module.
If differences of P on the lower subgroup admit 2^n-divisions
over an abelian upper field, a single multiplier 4, independent
of n and of all conductors, gives a continuous descended cocycle.
No inflation–restriction or fixed-exponent assumption occurs. -/
noncomputable section
namespace DotsCurve.Derivative
open AstraSelmer Center G5.AstraShear G5.AstraTate TateImage Filter
open scoped Classical Topology

variable {m : ℚ} {χ : Quad ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    {P Q A B : Geom m} {n : ℕ} {g h : cutGroup χ}

def move (m : ℚ) (g : cutGroup χ) : End (Geom m) := rho m g.val

@[simp] theorem move_one (P : Geom m) : move m (1:cutGroup χ) P=P := act_one P
theorem move_mul (g h : cutGroup χ) (P : Geom m) :
    move m (g*h) P=move m g (move m h P) := act_mul g.val h.val P

def AbelianAt (χ : Quad ℚ) (P : Geom m) : Prop :=
  ∀ a ∈ (commutator (cutGroup χ)).topologicalClosure, move m a P=P

theorem abelian_zero (χ : Quad ℚ) : AbelianAt χ (0:Geom m) := fun _ _ => map_zero _

theorem AbelianAt.add (hp : AbelianAt χ P) (hq : AbelianAt χ Q) : AbelianAt χ (P+Q) :=
  fun a ha => by rw [map_add,hp a ha,hq a ha]

theorem AbelianAt.sub (hp : AbelianAt χ P) (hq : AbelianAt χ Q) : AbelianAt χ (P-Q) :=
  fun a ha => by rw [map_sub,hp a ha,hq a ha]

theorem AbelianAt.nsmul (hp : AbelianAt χ P) (r : ℕ) : AbelianAt χ (r • P) :=
  fun a ha => by rw [map_nsmul,hp a ha]

theorem AbelianAt.zsmul (hp : AbelianAt χ P) (r : ℤ) : AbelianAt χ (r • P) :=
  fun a ha => by rw [map_zsmul,hp a ha]

theorem AbelianAt.transport (hp : AbelianAt χ P) (g : cutGroup χ) :
    AbelianAt χ (move m g P) := by
  intro a ha
  let N := (commutator (cutGroup χ)).topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  have hn : g⁻¹*a*g ∈ N := by simpa using Subgroup.Normal.conj_mem (H:=N) a ha g⁻¹
  rw [←move_mul,show a*g=g*(g⁻¹*a*g) by group,move_mul,hp _ hn]

theorem abelian_of_character {G : Type*} [CommMonoid G] [TopologicalSpace G] [T1Space G]
    (θ : cutGroup χ →* G) (hc : Continuous θ)
    (hf : ∀ a ∈ θ.ker, move m a P=P) : AbelianAt χ P := by
  have hk : (commutator (cutGroup χ)).topologicalClosure ≤ θ.ker :=
    (commutator (cutGroup χ)).topologicalClosure_minimal (comm_trivial θ)
      (isClosed_singleton.preimage hc)
  exact fun a ha => hf a (hk ha)

def Corrects (P : Geom m) (n : ℕ) (g : cutGroup χ) (A : Geom m) : Prop :=
  AbelianAt χ A ∧ (2^n:ℕ) • A=move m g P-P

theorem corrects_of_fixed (hf : move m g P=P) (n : ℕ) : Corrects P n g 0 :=
  ⟨abelian_zero χ,by rw [smul_zero,hf,sub_self]⟩

theorem Corrects.mul (hg : Corrects P n g A) (hh : Corrects P n h B) :
    Corrects P n (g*h) (move m g B+A) := by
  refine ⟨(hh.1.transport g).add hg.1,?_⟩
  rw [smul_add,←map_nsmul,hh.2,hg.2,map_sub,move_mul]
  abel

theorem Corrects.unique (d : Base m U χ τ)
    (ha : Corrects P n g A) (hb : Corrects P n g B) : (4:ℕ) • A=(4:ℕ) • B := by
  rw [←sub_eq_zero,←smul_sub]
  apply d.torsion_exponent (n:=n) _ (ha.1.sub hb.1)
  rw [smul_sub,ha.2,hb.2,sub_self]

variable {L : Subgroup (cutGroup χ)}

structure Descent (P Q : Geom m) (n : ℕ) (L : Subgroup (cutGroup χ))
    (z : L → Geom m) : Prop where
  division : (2^n:ℕ) • Q=P
  torsion : ∀ a, (2^n:ℕ) • z a=0
  crossed : ∀ a b, z (a*b)=move m a.val (z b)+z a
  continuous : IsLocallyConstant z
  formula : ∀ a A, Corrects P n a.val A →
    z a=(4:ℕ) • (move m a.val Q-Q-A)

theorem Descent.upstairs {z : L → Geom m} (h : Descent P Q n L z)
    {a : L} (ha : move m a.val P=P) :
    z a=move m a.val ((4:ℕ) • Q)-(4:ℕ) • Q := by
  rw [h.formula a 0 (corrects_of_fixed ha _),sub_zero,smul_sub,map_nsmul]

theorem descend (d : Base m U χ τ) (hq : (2^n:ℕ) • Q=P)
    (hc : ∀ g : L, ∃ A, Corrects P n g.val A) :
    ∃ z : L → Geom m, Descent P Q n L z := by
  choose a ha using hc
  let z : L → Geom m := fun g => (4:ℕ) • (move m g.val Q-Q-a g)
  have form (g : L) (A) (h : Corrects P n g.val A) :
      z g=(4:ℕ) • (move m g.val Q-Q-A) := by
    dsimp [z]
    rw [smul_sub,smul_sub (4:ℕ) (_-_) A,Corrects.unique d (ha g) h]
  have coc (g h : L) : z (g*h)=move m g.val (z h)+z g := by
    rw [form (g*h) _ ((ha g).mul (ha h))]
    simp only [z,Subgroup.coe_mul,move_mul,map_nsmul,map_sub,smul_sub,smul_add]
    abel
  have zero : ∀ᶠ g : L in 𝓝 1, z g=0 := by
    have hf : Tendsto (fun g : L => g.val.val) (𝓝 1) (𝓝 (1:Γ ℚ)) :=
      (show Continuous (fun g : L => g.val.val) by fun_prop).tendsto (1:L)
    filter_upwards [hf.eventually (act_stabilizer Q)] with g hg
    change move m g.val Q=Q at hg
    have hh : move m g.val P=P := by rw [←hq,map_nsmul,hg]
    rw [form g _ (corrects_of_fixed hh _),hg,sub_self,sub_zero,smul_zero]
  refine ⟨z,hq,?_,coc,?_,form⟩
  · intro g
    dsimp [z]
    rw [smul_comm,smul_sub (2^n:ℕ),smul_sub (2^n:ℕ),←map_nsmul,hq,(ha g).2,sub_self,smul_zero]
  · apply (IsLocallyConstant.iff_eventually_eq z).mpr
    intro g
    have ht : Tendsto (fun h : L => g⁻¹*h) (𝓝 g) (𝓝 1) := by
      simpa only [inv_mul_cancel] using
        (show Continuous (fun h : L => g⁻¹*h) by fun_prop).tendsto g
    filter_upwards [ht.eventually zero] with h hh
    have hc' := coc g (g⁻¹*h)
    rw [mul_inv_cancel_left,hh,map_zero,zero_add] at hc'
    exact hc'

end DotsCurve.Derivative
#print axioms DotsCurve.Derivative.descend
#print axioms DotsCurve.Derivative.Descent.upstairs

/-! CP225b. The cyclic derivative on the actual elliptic point group,
including the zero term in the trace and allowing signed integer a_l.
A norm relation gives a bona fide correction over the abelian field. -/
noncomputable section
namespace DotsCurve.Derivative
open AstraSelmer Center G5.AstraTate TateImage Finset
open scoped Classical

variable {m : ℚ} {χ : Quad ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    {X Y : Geom m} {n ℓ : ℕ} {g : cutGroup χ}

def orbitTrace (g : cutGroup χ) (r : ℕ) (Y : Geom m) : Geom m :=
  ∑ j ∈ range r, move m (g^j) Y

def diffPoint (g : cutGroup χ) (r : ℕ) (Y : Geom m) : Geom m :=
  ∑ j ∈ range r, j • move m (g^j) Y

theorem AbelianAt.derivative (h : AbelianAt χ Y) (g : cutGroup χ) (r : ℕ) :
    AbelianAt χ (diffPoint g r Y) := by
  intro a ha
  rw [diffPoint,map_sum]
  apply sum_congr rfl
  intro j _
  exact ((h.transport (g^j)).nsmul j) a ha

theorem discrete_diff {M : Type*} [AddCommGroup M] (f : ℕ → M) {r : ℕ}
    (hp : f r=f 0) :
    (∑ j ∈ range r, j • f (j+1)) - (∑ j ∈ range r, j • f j) =
      r • f 0 - ∑ j ∈ range r, f j := by
  have hsum := sum_range_sub f r
  rw [sum_sub_distrib,hp,sub_self,sub_eq_zero] at hsum
  have h := sum_range_sub (fun j => j • f j) r
  rw [sum_sub_distrib,hp,zero_smul,sub_zero] at h
  simp only [succ_nsmul,sum_add_distrib,hsum] at h
  rw [←h]
  abel

theorem norm_diff {r : ℕ} (hp : move m (g^r) Y=Y) :
    move m g (diffPoint g r Y)-diffPoint g r Y =
      r • Y-orbitTrace g r Y := by
  have h := discrete_diff (fun j => move m (g^j) Y) (r:=r) (by simpa using hp)
  simp only [diffPoint,orbitTrace,map_sum,map_nsmul,←move_mul,←pow_succ']
  simpa only [pow_zero,move_one] using h

theorem point_correction {r a : ℤ} {t : ℕ}
    (hX : AbelianAt χ X) (hY : AbelianAt χ Y)
    (hperiod : move m (g^t) Y=Y) (htrace : orbitTrace g t Y=a • X)
    (hr : (t:ℤ)=2^n*r) {s : ℤ} (hs : a=2^n*s) :
    Corrects (diffPoint g t Y) n g (r • Y-s • X) := by
  refine ⟨(hY.zsmul r).sub (hX.zsmul s),?_⟩
  rw [norm_diff hperiod,htrace,←Nat.cast_smul_eq_nsmul ℤ,←Nat.cast_smul_eq_nsmul ℤ t,
    Nat.cast_pow,Nat.cast_ofNat,hr,hs,smul_sub,mul_smul,mul_smul]

theorem counted_correction {p L : ℕ} {γ : Γ ℚ}
    (aux : Counted U χ τ p n L ℓ γ) (hX : AbelianAt χ X) (hY : AbelianAt χ Y)
    (hperiod : move m (g^(ℓ+1)) Y=Y)
    (htrace : letI : Fact ℓ.Prime := ⟨aux.prime⟩
              orbitTrace g (ℓ+1) Y=pointTrace m ℓ • X) :
    ∃ A, Corrects (diffPoint g (ℓ+1) Y) n g A := by
  let _ : Fact ℓ.Prime := ⟨aux.prime⟩
  have hd : (2^n:ℕ) ∣ ℓ+1 :=
    dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) aux.minus
  obtain ⟨r,hr⟩ := (show (2:ℤ)^n ∣ ((ℓ+1:ℕ):ℤ) by exact_mod_cast hd)
  obtain ⟨s,hs⟩ := aux.traceDvd
  exact ⟨_,point_correction hX hY hperiod htrace hr hs⟩

end DotsCurve.Derivative
#print axioms DotsCurve.Derivative.norm_diff
#print axioms DotsCurve.Derivative.counted_correction