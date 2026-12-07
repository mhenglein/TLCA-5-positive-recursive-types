import Problem5.Work.Q115BucketProof
import Problem5.Work.Q115FourteenTest

namespace Problem5.Work.Q115CoverageB
open Q115BucketProof
open Q115FourteenTest (fallback)

set_option Elab.async false
set_option maxRecDepth 240000
set_option maxHeartbeats 4000000000

certify_shape_row row2 using fallback at 2
certify_shape_row row4 using fallback at 4

end Problem5.Work.Q115CoverageB
