import ReciprocalSums.DescentCohomology.CTSpar
import ReciprocalSums.LocalOperators.Placed
import ReciprocalSums.LocalOperators.Lower

/-!
# A subrepresentation on eight actual horizontal positions
In the upper four positions the geometric two-torsion value is in
its rational line. Projecting the remaining coordinate and the upper
line gives two independent copies of the width-four arithmetic action.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Horizontal
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.EllipticCurves.Tower Filter
open ReciprocalSums.TameSymbols (bits bits_char)
open scoped Classical Topology

variable {K:Type} [Field K] [CharZero K] {h n:ℕ}
    {W:Window (Γ K)} {ξ:Γ K→*Digit h} {χ:Quad K}

def dye (r:ZMod 2) : Axis n→+Axis n where
  toFun x:=⟨fun i=>r*x.val i,fun i hi=>by change r*x.val i=0;rw [x.property _ hi,mul_zero]⟩
  map_zero':=Subtype.ext (funext fun _=>mul_zero _)
  map_add' x y:=Subtype.ext (funext fun _=>mul_add _ _ _)

theorem dye_add (r s:ZMod 2) (x:Axis n) : dye (r+s) x=dye r x+dye s x:=
  Subtype.ext (funext fun _=>add_mul _ _ _)

theorem dye_zero (x:Axis n) : dye 0 x=0:=
  Subtype.ext (funext fun _=>zero_mul _)

theorem dye_grow (r:ZMod 2) {b:ℕ} (hn:n≤b) (x:Axis n) :
    grow hn (dye r x)=dye r (grow hn x):=rfl

theorem dye_comm (r:ZMod 2) (f:Module.End ℤ (Axis n)) (x:Axis n) :
    f (dye r x)=dye r (f x):=by
  have h:∀s:ZMod 2,s=0∨s=1:=by decide
  rcases h r with rfl|rfl
  · rw [dye_zero,dye_zero,map_zero]
  have h' (x:Axis n):dye 1 x=x:=Subtype.ext (funext fun _=>one_mul _)
  rw [h',h']

abbrev Hull:=Axis 8×Axis 4
abbrev TwoAxes:=Axis 4×Axis 4

def under : Axis 4→+Axis 8 := grow (by decide)

def loft4 : Axis 8→+Axis 4 where
  toFun x:=⟨fun i=>x.val (4+i),fun i hi=>x.property _ (by omega)⟩
  map_zero':=rfl
  map_add' _ _:=rfl

theorem over_zero (x:Axis 4) : loft4 (under x)=0:=
  Subtype.ext (funext fun i=>x.property (4+i) (by omega))

theorem over_ker (x:Axis 8) : loft4 x=0 ↔ ∃y,under y=x:=by
  constructor
  · intro hx
    refine ⟨⟨x.val,?_⟩,rfl⟩
    intro i hi
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hi
    exact congrArg (pos j) hx
  rintro ⟨y,rfl⟩
  exact over_zero y

theorem over_sur : Function.Surjective loft4:=by
  intro x
  refine ⟨⟨fun i=>x.val (i-4),fun i hi=>x.property _ (by omega)⟩,Subtype.ext ?_⟩
  funext i
  change x.val (4+i-4)=x.val i
  rw [Nat.add_sub_cancel_left]

theorem over_roll (h₈:1+8≤h) (h₄:1+4≤h) (g:Γ K) (x:Axis 8) :
    loft4 (roll ξ h₈ g x)=roll ξ h₄ g (loft4 x):=by
  apply Subtype.ext
  funext i
  change (roll ξ h₈ g x).val (4+i)=(roll ξ h₄ g (loft4 x)).val i
  rw [roll_apply h₈ g x (4+i) (b:=7) (by decide),roll_apply h₄ g (loft4 x) i (b:=7) (by decide)]
  exact Finset.sum_congr rfl fun j _=>by rw [add_assoc] <;> rfl

def duo (ξ:Γ K→*Digit h) (h₄:1+4≤h) : Action (Γ K) TwoAxes where
  toFun g:=(roll ξ h₄ g).prodMap (roll ξ h₄ g)
  map_one':=by
    apply LinearMap.ext
    intro x
    change (roll ξ h₄ 1 x.1,roll ξ h₄ 1 x.2)=x
    rw [map_one]
    rfl
  map_mul' g f:=by
    apply LinearMap.ext
    intro x
    change (roll ξ h₄ (g*f) x.1,roll ξ h₄ (g*f) x.2)=_
    rw [map_mul]
    rfl

def glide (ξ:Γ K→*Digit h) (χ:Quad K) (h₈:1+8≤h) (g:Γ K) : Module.End ℤ Hull:=
  let h₄:1+4≤h:=by omega
  AddMonoidHom.toIntLinearMap {
    toFun x:=(roll ξ h₈ g x.1+under (dye (bits χ g) (roll ξ h₄ g x.2)),roll ξ h₄ g x.2)
    map_zero':=by simp only [Prod.fst_zero,Prod.snd_zero,map_zero,zero_add];rfl
    map_add' x y:=by
      simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
      exact Prod.ext (by dsimp only;abel) rfl }

def hull (ξ:Γ K→*Digit h) (χ:Quad K) (h₈:1+8≤h) : Action (Γ K) Hull where
  toFun:=glide ξ χ h₈
  map_one':=by
    apply LinearMap.ext
    intro x
    have h₄:1+4≤h:=by omega
    change (roll ξ h₈ 1 x.1 + under (dye (bits χ 1) (roll ξ h₄ 1 x.2)),roll ξ h₄ 1 x.2)=x
    rw [map_one,map_one,show bits χ 1=0 by simp [bits],dye_zero,map_zero,add_zero]
    rfl
  map_mul' g f:=by
    apply LinearMap.ext
    intro x
    have h₄:1+4≤h:=by omega
    have hu (z:Axis 4):roll ξ h₈ g (under z)=under (roll ξ h₄ g z):=
      (grow_roll (ξ:=ξ) (by decide:4≤8) h₄ h₈ g z).symm
    apply Prod.ext
    · change roll ξ h₈ (g*f) x.1 + under (dye (bits χ (g*f)) (roll ξ h₄ (g*f) x.2))=
        roll ξ h₈ g (roll ξ h₈ f x.1+under (dye (bits χ f) (roll ξ h₄ f x.2)))+
        under (dye (bits χ g) (roll ξ h₄ g (roll ξ h₄ f x.2)))
      rw [map_mul,map_mul,(bits_char χ).2 g (by trivial) f (by trivial),dye_add,map_add,
        map_add,hu,dye_comm,mul_apply_eq_comp,mul_apply_eq_comp]
      abel
    change roll ξ h₄ (g*f) x.2=roll ξ h₄ g (roll ξ h₄ f x.2)
    rw [map_mul,mul_apply_eq_comp]

theorem hull_admitted (ho:∀g∈W.outside,ξ g=1) (hc:Loc ξ)
    (hs:∀g∈W.outside,bits χ g=0) (h₈:1+8≤h) : Admits W (hull ξ χ h₈):=by
  have h₄:1+4≤h:=by omega
  have h0 (g:Γ K) (x:Hull):hull ξ χ h₈ g x=
      (roll ξ h₈ g x.1+under (dye (bits χ g) (roll ξ h₄ g x.2)),roll ξ h₄ g x.2):=rfl
  constructor
  · intro g hg
    apply LinearMap.ext
    intro x
    rw [h0,(admitted ho hc h₈).fixed g hg,(admitted ho hc h₄).fixed g hg,
      hs g hg,dye_zero,map_zero,add_zero]
    rfl
  intro x g
  filter_upwards [(admitted ho hc h₈).near x.1 g,(admitted ho hc h₄).near x.2 g,
    (bits_char χ).1 g] with f h₁ h₂ h₃
  rw [h0,h0,h₁,h₂,h₃]

def cut (ξ:Γ K→*Digit h) (χ:Quad K) (h₈:1+8≤h) :
    Short (roll ξ (by omega:1+4≤h)) (hull ξ χ h₈) (duo ξ (by omega)) where
  i:=under.prod 0
  p:=(loft4.comp (AddMonoidHom.fst _ _)).prod (AddMonoidHom.snd _ _)
  inj:=fun _ _ e=>grow_inj (by decide:4≤8) (congrArg Prod.fst e)
  sur:=by
    rintro ⟨x,y⟩
    obtain ⟨z,hz⟩:=over_sur x
    exact ⟨(z,y),Prod.ext hz rfl⟩
  ker:=by
    rintro ⟨x,y⟩
    change (loft4 x,y)=(0,0) ↔ ∃z,(under z,0)=(x,y)
    rw [Prod.mk.injEq,over_ker]
    constructor
    · rintro ⟨⟨z,rfl⟩,rfl⟩
      exact ⟨z,rfl⟩
    rintro ⟨z,hz⟩
    exact ⟨⟨z,congrArg Prod.fst hz⟩,(congrArg Prod.snd hz).symm⟩
  left:=by
    intro g x
    have h₄:1+4≤h:=by omega
    change (under (roll ξ h₄ g x),0)=
      (roll ξ h₈ g (under x)+under (dye (bits χ g) (roll ξ h₄ g 0)),roll ξ h₄ g 0)
    rw [map_zero,map_zero,map_zero,add_zero]
    exact Prod.ext (grow_roll (ξ:=ξ) (by decide:4≤8) h₄ h₈ g x) rfl
  right:=by
    intro g x
    have h₄:1+4≤h:=by omega
    change (loft4 (roll ξ h₈ g x.1+under (dye (bits χ g) (roll ξ h₄ g x.2))),roll ξ h₄ g x.2)=
      (roll ξ h₄ g (loft4 x.1),roll ξ h₄ g x.2)
    rw [map_add,over_zero,add_zero,over_roll h₈ h₄]

end ReciprocalSums.DescentCohomology.Horizontal
end

/-!
# Scalar slots are genuine strict cochains
At T-width eight and U=0 the two honest length-four rows are not
assumed to lift in pairs.  Instead put them in the quotient and count
through the exact sequence of the actual subrepresentation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Horizontal
open ReciprocalSums.Selmer (Γ Quad Ω resGal)
open ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter PowerSeries
open ReciprocalSums.TameSymbols (bits bits_char twist)
open scoped Classical Topology

variable {K:Type} [Field K] [CharZero K] {h:ℕ}
    {W:Window (Γ K)} {ξ:Γ K→*Digit h} {χ:Quad K}

def paired (h₄:1+4≤h) :
    (Block.First W (roll ξ h₄) × Block.First W (roll ξ h₄)) ↪ Block.First W (duo ξ h₄) where
  toFun x:=⟨fun g=>(x.1.val g,x.2.val g),by
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro g
      filter_upwards [x.1.property.1.near g,x.2.property.1.near g] with f h₁ h₂
      exact Prod.ext h₁ h₂
    · intro g hg
      exact Prod.ext (x.1.property.1.strict _ hg) (x.2.property.1.strict _ hg)
    · intro g hg f
      obtain ⟨h₁,h₂⟩:=x.1.property.1.coset _ hg f
      obtain ⟨h₃,h₄⟩:=x.2.property.1.coset _ hg f
      exact ⟨Prod.ext h₁ h₃,Prod.ext h₂ h₄⟩
    funext f g
    exact Prod.ext (congrFun (congrFun x.1.property.2 f) g)
      (congrFun (congrFun x.2.property.2 f) g)⟩
  inj':=by
    intro x y h
    exact Prod.ext (Subtype.ext (funext fun g=>congrArg (fun z:Block.First W (duo ξ h₄)=>(z.val g).1) h))
      (Subtype.ext (funext fun g=>congrArg (fun z:Block.First W (duo ξ h₄)=>(z.val g).2) h))

def pair_short (ξ:Γ K→*Digit h) (h₄:1+4≤h) :
    Short (roll ξ h₄) (duo ξ h₄) (roll ξ h₄) where
  i:=(AddMonoidHom.id _).prod 0
  p:=AddMonoidHom.snd _ _
  inj:=fun _ _ e=>congrArg Prod.fst e
  sur:=fun y=>⟨(0,y),rfl⟩
  ker:=by
    rintro ⟨x,y⟩
    change y=0 ↔ ∃z,(z,0)=(x,y)
    exact ⟨fun h=>⟨x,Prod.ext rfl h.symm⟩,fun ⟨_,e⟩=>(congrArg Prod.snd e).symm⟩
  left:=fun g x=>Prod.ext rfl (map_zero (roll ξ h₄ g)).symm
  right:=fun _ _=>rfl

theorem pair_inside (h₈:1+8≤h) (h₄:1+4≤h) (h0:Euler W (binary K))
    (ho:∀g∈W.outside,ξ g=1) (hc:Loc ξ) (hs:∀g∈W.outside,bits χ g=0) :
    Nonempty ((Block.First W (roll ξ h₄) × Block.First W (roll ξ h₄))
      ↪ Block.First W (hull ξ χ h₈)):=by
  have he:=axis_euler h0 ho hc h₄
  have hf:=(pair_short ξ h₄).finiteness he.finite he.finite
  obtain ⟨j⟩:=(cut ξ χ h₈).lower (hull_admitted ho hc hs h₈) he hf
  exact ⟨(paired h₄).trans j⟩

theorem odd_sign {g:Γ K} (hg:g∈TopOdd (Γ K)) (χ:Quad K) : bits χ g=0:=by
  have h0:bits χ 1=0:=by simp [bits]
  have hp (r:ℕ) : bits χ (g^r)=r • bits χ g:=by
    induction r with
    | zero=>rw [pow_zero,h0,zero_smul]
    | succ r ih=>rw [pow_succ,(bits_char χ).2 _ (by trivial) _ (by trivial),
        ih,add_smul,one_smul]
  obtain ⟨r,⟨k,hk⟩,hr⟩:=odd_nhds hg ((bits_char χ).1 1)
  have h2:(2:ℕ) • bits χ g=0:=by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rw [hp,hk,add_smul,one_smul,mul_comm 2,mul_smul,h2,smul_zero,zero_add,h0] at hr
  exact hr

end ReciprocalSums.DescentCohomology.Horizontal

namespace ReciprocalSums.DescentCohomology.Horizontal
open ReciprocalSums.Selmer (Γ Quad Ω resGal)
open ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Relative
open ReciprocalSums.EllipticCurves.Tower Filter PowerSeries ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.TameSymbols (bits bits_char twist)
open scoped Classical Topology
variable {K:IntermediateField ℚ AA} {ρ:Γ K→*K.fixingSubgroup}
    {h N:ℕ} {F:K→+*ℚ_[2]} {ξ:Γ K→*Digit h} {J:Set (Γ K)}

abbrev Four (ξ:Γ K→*Digit h) (ρ:Γ K→*K.fixingSubgroup) (N:ℕ) (F:K→+*ℚ_[2]) :=
  Tame.Scalar 3 (fun g=>twist (Artin.project ξ g)) ρ N F

def read4 (x:Four ξ ρ N F) (g:Γ K) : Axis 4:=
  ⟨fun i=>if i≤3 then coeff (3-i) (x.val g) else 0,fun i hi=>ite_eq_right (by omega:¬i≤3)⟩

theorem read4_at (x:Four ξ ρ N F) (g:Γ K) {i:ℕ} (hi:i≤3) :
    (read4 x g).val i=coeff (3-i) (x.val g):=ite_eq_left hi

theorem read4_zero (x:Four ξ ρ N F) {g:Γ K} (h:x.val g=0) : read4 x g=0:=by
  apply Subtype.ext
  funext i
  simp [read4,h]

theorem read4_loc (x:Four ξ ρ N F) : Loc (read4 x):=by
  intro g
  have ht:=eventually_all.mpr (fun i:Fin 4=>
    (x.property.1 (3-i.val) (Nat.sub_le _ _)).1 g)
  filter_upwards [ht] with s hs
  apply Subtype.ext
  funext i
  by_cases hi:i≤3
  · rw [read4_at x s hi,read4_at x g hi]
    exact hs ⟨i,Nat.lt_succ_of_le hi⟩
  exact ((read4 x s).property i (by omega)).trans ((read4 x g).property i (by omega)).symm

theorem read4_mul (x:Four ξ ρ N F) (h₄:1+4≤h) (g f:Γ K) :
    read4 x (g*f)=read4 x g+roll ξ h₄ g (read4 x f):=by
  apply Subtype.ext
  funext i
  by_cases hi:i≤3
  · change (read4 x (g*f)).val i=(read4 x g).val i+(roll ξ h₄ g (read4 x f)).val i
    rw [read4_at x _ hi,read4_at x _ hi,roll_apply h₄ g (read4 x f) i (b:=3) (by decide),
      (x.property.1 (3-i) (Nat.sub_le _ _)).2 g f,map_add,coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l=>
      coeff j (twist (Artin.project ξ g))*coeff l (x.val f))]
    congr 1
    rw [←Finset.sum_subset (Finset.range_mono
      (show 3-i+1≤3+1 by omega)) (f:=fun j=>
        (Artin.project ξ g).choose j • (read4 x f).val (i+j)) (by
          intro j _ hj
          rw [Finset.mem_range] at hj
          rw [(read4 x f).property (i+j) (by omega),smul_zero])]
    refine Finset.sum_congr rfl fun j hj=>?_
    rw [Finset.mem_range] at hj
    rw [nsmul_eq_mul,Spread.twist_at,read4_at x f (by omega:i+j≤3),
      show 3-(i+j)=3-i-j by omega]
  exact ((read4 x (g*f)).property i (by omega)).trans
    ((read4 x g+roll ξ h₄ g (read4 x f)).property i (by omega)).symm

theorem read4_odd (x:Four ξ ρ N F) (h₄:1+4≤h) (hc:Continuous ξ)
    {g:Γ K} (hg:g∈TopOdd (Γ K)) : read4 x g=0:=by
  have h0:read4 x 1=0:=by
    have ht:=read4_mul x h₄ 1 1
    rw [one_mul,map_one,one_apply_eq_self] at ht
    exact (add_left_cancel ((add_zero _).trans ht)).symm
  have he:roll ξ h₄ g=1:=by
    change (1+(advance:Module.End ℤ (Axis 4)))^Artin.project ξ g=1
    rw [Artin.project,odd_digit hc hg,show (1:Digit h).toAdd.val=0 from ZMod.val_zero,pow_zero]
  have hp (r:ℕ) : read4 x (g^r)=r • read4 x g:=by
    induction r with
    | zero=>rw [pow_zero,h0,zero_smul]
    | succ j ih=>rw [pow_succ',read4_mul x h₄,he,one_apply_eq_self,ih,add_smul,one_smul,add_comm]
  obtain ⟨r,⟨k,hk⟩,hr⟩:=odd_nhds hg (read4_loc x 1)
  have h2:(2:ℕ) • read4 x g=0:=by simpa only [pow_one] using (killed (read4 x g))
  rw [hp,hk,add_smul,one_smul,mul_comm 2,mul_smul,h2,smul_zero,zero_add,h0] at hr
  exact hr

def load4 (h₄:1+4≤h) (hc:Continuous ξ) (ho:∀g∈J,ξ g=1)
    (hj:J⊆ReciprocalSums.DescentCohomology.First.away ρ N) : Four ξ ρ N F ↪ Block.First (placed J F) (roll ξ h₄) where
  toFun x:=⟨read4 x,by
    refine ⟨⟨read4_loc x,?_,?_⟩,?_⟩
    · rintro _ ⟨s,rfl⟩
      exact read4_zero x (x.property.2.2.1 s)
    · intro g hg f
      have hz:read4 x g=0 ∧ ξ g=1:=by
        rcases hg with hj'|hg'
        · exact ⟨read4_zero x (x.property.2.1 _ (hj hj')),ho _ hj'⟩
        exact ⟨read4_odd x h₄ hc hg',odd_digit hc hg'⟩
      have hr:roll ξ h₄ g=1:=by
        change (1+(advance:Module.End ℤ (Axis 4)))^Artin.project ξ g=1
        rw [Artin.project,hz.2,show (1:Digit h).toAdd.val=0 from ZMod.val_zero,pow_zero]
      rw [read4_mul x h₄,read4_mul x h₄,hz.1,hr,one_apply_eq_self,zero_add,map_zero,add_zero]
      exact ⟨rfl,rfl⟩
    funext g f
    change read4 x g+roll ξ h₄ g (read4 x f)-read4 x (g*f)=0
    rw [read4_mul x h₄,sub_self]⟩
  inj':=by
    intro x y h
    apply Subtype.ext
    funext g
    ext i
    by_cases hi:i≤3
    · have ht:(read4 x g).val (3-i)=(read4 y g).val (3-i):=
        congrArg (fun z:Block.First (placed J F) (roll ξ h₄)=>(z.val g).val (3-i)) h
      rwa [read4_at _ _ (Nat.sub_le _ _),read4_at _ _ (Nat.sub_le _ _),Nat.sub_sub_self hi] at ht
    exact (x.property.2.2.2 g i (not_le.mp hi)).trans (y.property.2.2.2 g i (not_le.mp hi)).symm

theorem scalar_inside (h₈:1+8≤h) (hc:Continuous ξ) (ho:∀g∈J,ξ g=1)
    (hj:J⊆ReciprocalSums.DescentCohomology.First.away ρ N) (h0:Euler (placed J F) (binary K))
    {χ:Quad K} (hs:∀g∈J,bits χ g=0) :
    Nonempty ((Four ξ ρ N F × Four ξ ρ N F)
      ↪ Block.First (placed J F) (hull ξ χ h₈)):=by
  have h₄:1+4≤h:=by omega
  have h₁:∀g∈(placed J F).outside,ξ g=1:=fun _ h=>h.elim (ho _) (odd_digit hc)
  have h₂:∀g∈(placed J F).outside,bits χ g=0:=fun _ h=>h.elim (hs _) (fun hh=>odd_sign hh χ)
  obtain ⟨j⟩:=pair_inside h₈ h₄ h0 h₁ (digit_local ξ hc) h₂
  let f:=load4 (F:=F) h₄ hc ho hj
  let u:(Four ξ ρ N F × Four ξ ρ N F) ↪ (Block.First (placed J F) (roll ξ h₄) ×
       Block.First (placed J F) (roll ξ h₄)):=
    ⟨fun x=>(f x.1,f x.2),fun _ _ e=>Prod.ext (f.injective (congrArg Prod.fst e))
      (f.injective (congrArg Prod.snd e))⟩
  exact ⟨u.trans j⟩

end ReciprocalSums.DescentCohomology.Horizontal
end
