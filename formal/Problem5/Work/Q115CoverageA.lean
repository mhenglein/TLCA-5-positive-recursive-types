import Problem5.Work.Q115BucketProof
import Problem5.Work.Q115FourteenTest

namespace Problem5.Work.Q115CoverageA
open Q115BucketProof
open Q115FourteenTest (fallback)

set_option Elab.async false
set_option maxRecDepth 240000
set_option maxHeartbeats 4000000000

certify_shape_row row1 using fallback at 1
certify_shape_row row5 using fallback at 5
certify_shape_row row6 using fallback at 6

end Problem5.Work.Q115CoverageA
